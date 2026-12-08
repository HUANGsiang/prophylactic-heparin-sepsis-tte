# Sensitivity analyses for the 24-hour landmark study of early prophylactic heparin
# Rscript Landmark_Sensitivity_EN.R data sensitivity_results
# Optional third argument: truncation, leave_one_out, baseline_only, or a single scenario.
# Appendices 15-17: strategy-specific truncation, leave-one-database-out and baseline-only CCW.
# Inputs in data/: clinical.csv and trajectories.csv contain the prepared 24-hour landmark risk sets.
# clinical.csv: imp, id, arm, immune, source, outcome, start, stop, event, competing
# trajectories.csv: imp, id, arm, immune, marker, day, baseline, value
# imp = 1-5; arm = 1 for early treatment; immune = 1 for immunosuppression. Times are days since diagnosis.
# Refit inputs: imputations_main*.rds and imputations_infection*.rds (each a list of five diagnosis-time cohorts),
# patient_factors.rds (ALC observation probabilities), and comorbidities_normalized.csv if stored separately.
# id is the stable analysis_id or original main-cohort row number. Previously fitted interval weights are ignored.
# Clinical risks and risk differences are fractions in the CSV. The forest plot uses percentage points for differences.

library(data.table)
library(survival)
library(geepack)
library(ggplot2)
library(splines)
setDTthreads(2L)

# 1. Clone, censor and weight on the diagnosis-time cohorts ----

ccw_baseline <- c("age", "sex", "height", "weight", "log_pre_sepsis",
                  "icu_admission_source", "baseline_immunosuppression", "baseline_sofa",
                  "charlson_index", "malignancy", "advanced_liver_disease",
                  "copd", "diabetes", "chronic_kidney_disease")
ccw_predictors <- c(ccw_baseline, "sofa_tv", "mv_tv", "crrt_tv")

# Hourly probability of remaining untreated in the no-early-heparin strategy.
weight_no_early <- function(risk, predictors) {
  time_term <- "splines::ns(hour_start, df = 3)"
  training <- risk[fit == TRUE]
  numerator <- glm(reformulate(time_term, "started"), data = training,
                   family = binomial(), na.action = na.fail)
  denominator <- glm(reformulate(c(time_term, predictors), "started"),
                     data = training, family = binomial(), na.action = na.fail)
  q <- predict(numerator, newdata = risk, type = "response")
  p <- predict(denominator, newdata = risk, type = "response")
  stopifnot(numerator$converged, denominator$converged)
  risk[, ratio := (1 - q) / (1 - p)]
  setorder(risk, id, hour_start)
  # The interval begins with the weight accumulated through the preceding hour.
  risk[, cp := cumprod(ratio), by = id]
  risk[, ipcw := shift(cp, fill = 1), by = id]
  risk
}

# At 24 hours, fit initiation by the deadline among all patients still followed.
weight_early <- function(decision, predictors) {
  numerator <- glm(started ~ 1, data = decision, family = binomial())
  denominator <- glm(reformulate(predictors, "started"), data = decision,
                     family = binomial(), na.action = na.fail)
  stopifnot(numerator$converged, denominator$converged)
  predict(numerator, newdata = decision, type = "response") /
    predict(denominator, newdata = decision, type = "response")
}

build_raw_ccw_panel <- function(d, predictors = ccw_predictors) {
  patients <- as.data.table(d)
  n <- nrow(patients)
  end_h <- 24 * patients$time_28d
  start_h <- as.numeric(patients$sc_heparin_start_hours)
  start_h[is.na(start_h)] <- Inf
  stopifnot(!anyDuplicated(patients$analysis_id), all(is.finite(end_h) & end_h > 0),
            all(start_h >= 0), all(patients$death_28d %in% 0:1))
  start_h <- pmax(start_h, 1e-6)
  if (any(patients$death_28d == 1L & is.finite(start_h) & start_h > end_h)) {
    stop("Treatment initiation occurs after death.")
  }

  # Hour 0 uses baseline SOFA and zero cumulative support. Carry the last value forward.
  history <- function(columns, baseline) {
    x <- cbind(baseline, as.matrix(patients[, ..columns]))
    for (j in 2:25) {
      missing <- is.na(x[, j])
      x[missing, j] <- x[missing, j - 1L]
    }
    x
  }
  use_hourly <- any(c("sofa_tv", "mv_tv", "crrt_tv") %in% predictors)
  if (use_hourly) {
    sofa <- history(sprintf("sofa_%02dh", 1:24), patients$baseline_sofa)
    mv <- history(sprintf("MV_cum_%02dh", 1:24), numeric(n))
    crrt <- history(sprintf("CRRT_cum_%02dh", 1:24), numeric(n))
  }
  covariates_at <- function(ids, hours) {
    if (!use_hourly) return(patients[ids, ..ccw_baseline])
    index <- cbind(ids, hours + 1L)
    cbind(patients[ids, ..ccw_baseline],
          data.table(sofa_tv = sofa[index], mv_tv = mv[index], crrt_tv = crrt[index]))
  }

  # Arm 0 is censored at the first dose in (k, k+1]. A tied death takes precedence.
  ids <- rep(seq_len(n), each = 24L)
  k <- rep(0:23, n)
  keep <- k < end_h[ids] & k < start_h[ids]
  ids <- ids[keep]
  k <- k[keep]
  risk <- data.table(id = ids, hour_start = k, hour_end = k + 1L)
  risk[, started := as.integer(start_h[id] <= hour_end & start_h[id] < end_h[id])]
  risk[, fit := end_h[id] >= hour_end | started == 1L]
  risk <- weight_no_early(cbind(risk, covariates_at(ids, k)), predictors)
  control <- risk[, .(id, tstart = hour_start,
                      tstop = pmin(hour_end, end_h[id], fifelse(started == 1L, start_h[id], Inf)),
                      event = as.integer(started == 0L & patients$death_28d[id] == 1L & end_h[id] <= hour_end),
                      ipcw)]
  last_control <- risk[, .(ipcw = last(cp)), by = id]
  deferred <- which(end_h > 24 & start_h > 24)
  post_control <- data.table(id = deferred, tstart = rep(24, length(deferred)), tstop = end_h[deferred],
                             event = patients$death_28d[deferred],
                             ipcw = last_control$ipcw[match(deferred, last_control$id)])
  control <- rbindlist(list(control, post_control))

  # Arm 1 retains both starters and nonstarters during the grace period. Only starters continue past hour 24.
  continuing <- which(end_h > 24)
  decision_hour <- pmin(24, floor(start_h[continuing]))
  decision <- cbind(data.table(id = continuing, started = as.integer(start_h[continuing] <= 24)),
                    covariates_at(continuing, decision_hour))
  decision[, ipcw := weight_early(decision, predictors)]
  early_pre <- data.table(id = seq_len(n), tstart = 0, tstop = pmin(end_h, 24),
                          event = as.integer(end_h <= 24 & patients$death_28d == 1L), ipcw = 1)
  early_post <- decision[started == 1L, .(id, tstart = rep(24, .N), tstop = end_h[id],
                                           event = patients$death_28d[id], ipcw)]
  early <- rbindlist(list(early_pre, early_post))

  control[, arm := 0L]
  early[, arm := 1L]
  panel <- rbindlist(list(control, early))[tstop > tstart]
  panel[, `:=`(source = patients$source[id], tstart = tstart / 24, tstop = tstop / 24)]
  setorder(panel, id, arm, tstart)
  panel
}

# 2. Refit scenario weights and observation factors ----
sensitivity_rules <- c(none = 0, p005_p995 = .005, p01_p99 = .01, p025_p975 = .025,
                       p05_p95 = .05, drop_MIMIC = .01, drop_eICU = .01,
                       drop_NWICU = .01, drop_SICdb = .01, baseline_only = .01)

# One CCW fit supplies all truncation cutoffs. Each database omission and baseline-only model is refitted.
scenario_snapshots <- function(d, factors, scope, mi, model, scenarios) {
  keys <- as.character(d$analysis_id)
  observed_arm <- as.integer(!is.na(d$sc_heparin_start_hours) & d$sc_heparin_start_hours <= 24)
  predictors <- if (model == "baseline_only") ccw_baseline else ccw_predictors
  raw <- build_raw_ccw_panel(d, predictors = predictors)
  stopifnot(all(is.finite(raw$ipcw) & raw$ipcw > 0))
  setorder(raw, id, arm, tstart)
  terminal <- raw[, .(value = last(ipcw)), by = .(arm, id)]
  # Calculate terminal quantiles before removing the archive's near-zero intervals.
  raw <- raw[tstop - tstart > 1e-6]
  snap <- raw[tstart == 1 & tstop > 1, .(id, arm, value = ipcw)]
  stopifnot(!anyDuplicated(snap$id), all(snap$arm == observed_arm[snap$id]))
  if (scope == "main") {
    last_actual <- raw[arm == observed_arm[id], .(value = last(ipcw)), by = id][order(id)]
    stopifnot(identical(as.integer(last_actual$id), seq_len(nrow(d))), all(factors$arm == observed_arm))
  }
  rm(raw)
  weights <- diagnostics <- list()
  for (scenario in scenarios) {
    tail_p <- unname(sensitivity_rules[scenario])
    limits <- terminal[, {
      bounds <- if (tail_p == 0) c(0, Inf) else quantile(value, c(tail_p, 1 - tail_p), names = FALSE, type = 7)
      list(lower = bounds[1], upper = bounds[2])
    }, by = arm][order(arm)]
    clip <- function(value, arm) pmin(pmax(value, limits$lower[arm + 1L]), limits$upper[arm + 1L])
    multiplier <- rep(1, nrow(d))
    scale <- NA_real_
    if (scope == "main") {
      # Keep the archived observation probabilities; normalize against this scenario's weights and population.
      in_window <- which(factors$window)
      observed <- as.integer(factors$measured[in_window]) / factors$p_used[in_window]
      w <- clip(last_actual$value[in_window], observed_arm[in_window])
      scale <- sum(w) / sum(w * observed)
      multiplier[in_window] <- scale * observed
      stopifnot(is.finite(scale), all(is.finite(multiplier) & multiplier >= 0))
    }
    weights[[scenario]] <- snap[, .(scenario, cohort = scope, imp = mi, key = keys[id], arm,
        source = as.character(d$source[id]), immune = as.integer(as.character(d$baseline_immunosuppression[id])),
        ccw = clip(value, arm), alc_factor = multiplier[id])]
    diagnostics[[scenario]] <- limits[, .(scenario, cohort = scope, imp = mi, arm, n_at_diagnosis = nrow(d),
      n_compatible_after_24h = tabulate(snap$arm + 1L, 2L)[arm + 1L], lower, upper, alc_scale = scale)]
  }
  list(weights = rbindlist(weights), diagnostics = rbindlist(diagnostics))
}

sensitivity_weights <- function(data_dir, scenarios = names(sensitivity_rules)) {
  stopifnot(length(scenarios) > 0L, !anyDuplicated(scenarios), all(scenarios %in% names(sensitivity_rules)))
  design <- ifelse(startsWith(scenarios, "drop_") | scenarios == "baseline_only", scenarios, "full")
  files <- list.files(data_dir, "^imputations_(main|infection)(_[[:alnum:]]+)?[.]rds$", full.names = TRUE)
  cov_file <- file.path(data_dir, "comorbidities_normalized.csv")
  covars <- if (file.exists(cov_file)) fread(cov_file, colClasses = c(analysis_id = "character"))
  if (!is.null(covars)) stopifnot(!anyDuplicated(covars$analysis_id))
  factors <- as.data.table(readRDS(file.path(data_dir, "patient_factors.rds")))
  parts <- list()
  for (scope in c("main", "infection")) {
    models <- unique(design)
    if (scope == "infection") models <- models[!startsWith(models, "drop_")]
    if (!length(models)) next
    path <- files[startsWith(basename(files), paste0("imputations_", scope))]
    if (length(path) != 1L) stop("Expected one imputed cohort file for ", scope)
    completed <- readRDS(path)
    stopifnot(length(completed) == 5L)
    first <- completed[[1L]]
    ids <- as.character(first$analysis_id)
    stopifnot(length(ids) == nrow(first), !anyNA(ids), !anyDuplicated(ids))
    if (scope == "main") {
      roster <- data.table(id = seq_along(ids), analysis_id = ids, source = as.character(first$source),
                           immune = as.integer(as.character(first$baseline_immunosuppression)))
      setnames(roster, "analysis_id", "key")
    } else stopifnot(all(ids %in% roster$key))
    for (mi in seq_along(completed)) {
      d <- as.data.frame(completed[[mi]])
      stopifnot(identical(as.character(d$analysis_id), ids),
                identical(as.character(d$source), as.character(first$source)))
      missing_cov <- setdiff(ccw_baseline, names(d))
      if (length(missing_cov)) {
        ix <- match(ids, covars$analysis_id)
        stopifnot(all(missing_cov %in% names(covars)), !anyNA(ix))
        d[missing_cov] <- as.data.frame(covars[ix, ..missing_cov])
      }
      f <- if (scope == "main") factors[imp == mi][order(id)]
      if (scope == "main") {
        stopifnot(identical(as.integer(f$id), seq_len(nrow(d))))
        if ("analysis_id" %in% names(f)) stopifnot(identical(as.character(f$analysis_id), ids))
        if ("source" %in% names(f)) stopifnot(identical(as.character(f$source), as.character(d$source)))
      }
      for (model in models) {
        message("CCW: ", scope, ", imputation ", mi, ", model ", model)
        keep <- rep(TRUE, nrow(d))
        if (startsWith(model, "drop_")) {
          keep <- d$source != sub("^drop_", "", model)
          stopifnot(any(keep), any(!keep))
        }
        piece <- scenario_snapshots(d[keep, , drop = FALSE], if (scope == "main") f[keep],
                                    scope, mi, model, scenarios[design == model])
        parts[[length(parts) + 1L]] <- piece
      }
    }
    rm(completed, first, d)
    invisible(gc())
  }
  list(weights = rbindlist(lapply(parts, "[[", "weights")), main_ids = roster$key, roster = roster,
       diagnostics = rbindlist(lapply(parts, "[[", "diagnostics")))
}

# 3. Landmark outcomes and longitudinal GEE ----

pool_clinical <- function(q, u, n, transform = identity) {
  stopifnot(length(q) == 5L)
  fit <- mice::pool.scalar(q, u, n = min(n), rule = "rubin1987")
  se <- sqrt(fit$t)
  margin <- qt(0.975, fit$df) * se
  list(estimate = transform(fit$qbar), lower = transform(fit$qbar - margin),
       upper = transform(fit$qbar + margin), p = 2 * pt(-abs(fit$qbar / se), fit$df))
}

# Contrast effects in the two disjoint baseline immune groups.
by_immune <- function(z, estimate, contrast_metric) {
  groups <- list(overall = z, immunosuppressed = z[immune == 1], not_immunosuppressed = z[immune == 0])
  rows <- rbindlist(lapply(groups, estimate), idcol = "group")
  a <- rows[group == "immunosuppressed" & metric == contrast_metric]
  b <- rows[group == "not_immunosuppressed" & metric == contrast_metric]
  rbind(rows, data.table(group = "interaction", metric = contrast_metric,
                         q = a$q - b$q, u = a$u + b$u, n = a$n + b$n))
}

cox_effect <- function(z) {
  fit <- coxph(Surv(start, stop, event) ~ arm + strata(source), data = z,
               weights = weight, cluster = id, robust = TRUE, ties = "efron")
  data.table(metric = "HR", q = unname(coef(fit)[1]), u = vcov(fit)[1, 1], n = uniqueN(z$id))
}

risk_effects <- function(z, horizon) {
  ids <- unique(z$id)
  by_arm <- lapply(0:1, function(a) {
    rows <- z[arm == a]
    rows[, status := factor(event + 2L * competing, 0:2, c("censored", "target", "competing"))]
    fit <- survfit(Surv(start, stop, status) ~ 1, data = rows, weights = weight, id = id,
                   model = TRUE, timefix = FALSE, se.fit = FALSE)
    risk <- summary(fit, times = horizon)$pstate[, "target"]
    score <- residuals(fit, times = horizon, collapse = TRUE, weighted = TRUE)
    influence <- numeric(length(ids))
    influence[match(rownames(score), ids)] <- score[, "target"]
    list(risk = risk, influence = influence)
  })
  risks <- vapply(by_arm, "[[", numeric(1), "risk")
  variance <- sum((by_arm[[2]]$influence - by_arm[[1]]$influence)^2)
  data.table(metric = c("risk_control", "risk_early", "RD"), n = length(ids),
             q = c(risks, diff(risks)), u = c(NA_real_, NA_real_, variance))
}

gee_contrast <- function(fits, X) {
  q <- sapply(fits, function(f) drop(X %*% f$beta))
  u <- sapply(fits, function(f) rowSums((X %*% f$cov) * X))
  b <- apply(q, 1, var)
  extra <- (1 + 1 / ncol(q)) * b
  se <- sqrt(rowMeans(u) + extra)
  df <- ifelse(b > 1e-25, (ncol(q) - 1) * (1 + rowMeans(u) / extra)^2, Inf)
  estimate <- rowMeans(q)
  margin <- qt(.975, df) * se
  data.table(estimate, lower = estimate - margin, upper = estimate + margin,
             p = 2 * pt(-abs(estimate / se), df))
}

# Estimate the same landmark endpoints under the scenario weights.
sensitivity_clinical <- function(clinical, include_infection) {
  stopifnot(all(clinical$start >= 1), all(clinical$stop > clinical$start),
            all(is.finite(clinical$weight) & clinical$weight > 0))
  horizons <- data.table(outcome = c("mortality", "mortality", "lymphopenia", "infection"),
                         day = c(7, 28, 4, 28))
  if (!include_infection) horizons <- horizons[outcome != "infection"]

  fit_hr <- function(endpoint, horizon) {
    d <- clinical[outcome == endpoint & start < horizon]
    stopifnot(setequal(d$imp, 1:5))
    d[, event := as.integer(event == 1 & stop <= horizon)]
    d[, stop := pmin(stop, horizon)]
    fits <- d[, by_immune(.SD, cox_effect, "HR"), by = imp]
    fits[, pool_clinical(q, u, n, exp), by = group][,
      `:=`(outcome = endpoint, day = horizon, metric = fifelse(group == "interaction", "HR_ratio", "HR"))]
  }
  hrs <- rbindlist(Map(fit_hr, horizons$outcome, horizons$day))

  # The NLR risk difference uses patient-paired Aalen-Johansen influence values.
  nlr <- clinical[outcome == "nlr"]
  stopifnot(setequal(nlr$imp, 1:5))
  per_imp <- nlr[, by_immune(.SD, function(x) risk_effects(x, 7), "RD"), by = imp]
  risks <- per_imp[, {
    if (metric[1L] == "RD") pool_clinical(q, u, n)
    else list(estimate = mean(q), lower = NA_real_, upper = NA_real_, p = NA_real_)
  }, by = .(group, metric)][, `:=`(outcome = "nlr", day = 7)]
  rbindlist(list(hrs, risks), use.names = TRUE)
}

# Apply the D1 multivariate Wald test to a linear contrast in each of the five imputations.
sensitivity_d1 <- function(fits, contrast) {
  estimates <- sapply(fits, function(f) drop(contrast %*% f$beta))
  covariance <- lapply(fits, function(f) contrast %*% f$cov %*% t(contrast))
  pooled <- rowMeans(estimates)
  within <- Reduce("+", covariance) / length(fits)
  k <- nrow(contrast)
  m <- length(fits)
  r <- max(0, (1 + 1/m) * sum(diag(solve(within, cov(t(estimates))))) / k)
  statistic <- drop(crossprod(pooled, solve(within, pooled))) / (k * (1 + r))
  v <- k * (m - 1)
  df2 <- if (r == 0) Inf else 4 + (v - 4) * (1 + (1 - 2/v) / r)^2
  data.table(F = statistic, df1 = k, df2 = df2, p = pf(statistic, k, df2, lower.tail = FALSE))
}

sensitivity_gee <- function(labs) {
  d <- copy(labs)
  stopifnot(!anyNA(d[, .(id, imp, weight, baseline, value, day, arm, immune, marker)]),
            !anyDuplicated(d, by = c("id", "imp", "day", "marker")),
            all(d$arm %in% 0:1), all(d$immune %in% 0:1), all(d$day %in% 2:7),
            all(is.finite(d$weight) & d$weight > 0))
  d[, `:=`(change = value - baseline, cluster = match(id, unique(id)))]
  setorder(d, imp, cluster, day)
  model <- change ~ arm * ns(day, knots = c(11/3, 16/3), Boundary.knots = c(2, 7))
  formulas <- list(overall = model, joint = update(model, . ~ . * immune))
  days <- seq(2, 7, length.out = 101)
  knots <- c(2, 11/3, 16/3, 7)
  curves <- tests <- list()

  for (biomarker in c("ALC", "NLR")) {
    imputations <- split(d[marker == biomarker], by = "imp")
    stopifnot(identical(sort(names(imputations)), as.character(1:5)))
    for (scope in names(formulas)) {
      formula <- formulas[[scope]]
      # Use one overall GEE and one joint model with treatment-by-time-by-immune interaction.
      fits <- lapply(imputations, function(z) {
        fit <- geeglm(formula, data = z, id = cluster, weights = weight, family = gaussian(),
                      corstr = "independence", std.err = "san.se")
        stopifnot(fit$geese$error == 0, all(is.finite(coef(fit))), all(is.finite(vcov(fit))))
        list(beta = coef(fit), cov = vcov(fit))
      })
      design <- function(days, arm, immune)
        model.matrix(delete.response(terms(formula)), data.frame(day = days, arm = arm, immune = immune))
      delta <- function(days, immune) design(days, 1, immune) - design(days, 0, immune)
      groups <- if (scope == "overall") "overall" else c("not_immunosuppressed", "immunosuppressed", "interaction")
      for (group in groups) {
        if (group == "interaction") {
          population <- list(difference_of_differences = delta(days, 1) - delta(days, 0))
          joint <- delta(knots, 1) - delta(knots, 0)
        } else {
          state <- as.integer(group == "immunosuppressed")
          population <- list(control = design(days, 0, state), early = design(days, 1, state),
                             difference = delta(days, state))
          joint <- delta(knots, state)
        }
        group_label <- group
        key <- paste(biomarker, group)
        estimates <- rbindlist(lapply(population, function(x) gee_contrast(fits, x)[, day := days]),
                               idcol = "contrast")
        curves[[key]] <- estimates[, `:=`(marker = biomarker, group = group_label)]

        # Four knot values span the curve; subtract its day 2 value to test the three time terms.
        time_terms <- sweep(joint[-1, , drop = FALSE], 2, joint[1, ], "-")
        tests[[key]] <- rbindlist(list(full_curve = sensitivity_d1(fits, joint),
                                      change_over_time = sensitivity_d1(fits, time_terms)), idcol = "test")[,
          `:=`(marker = biomarker, group = group_label)]
      }
    }
  }
  counts <- function(z) z[, .(patients = uniqueN(id), person_days = .N), by = .(marker, arm)]
  first <- d[imp == 1L]
  groups <- list(overall = first, not_immunosuppressed = first[immune == 0], immunosuppressed = first[immune == 1])
  list(curves = rbindlist(curves), tests = rbindlist(tests),
       counts = rbindlist(lapply(groups, counts), idcol = "group"))
}

sensitivity_outcomes <- function(clinical, labs, include_infection = TRUE) {
  c(list(clinical = sensitivity_clinical(clinical, include_infection)), sensitivity_gee(labs))
}

# Match the landmark records to the original main-cohort patient identifiers.
link_patients <- function(rows, roster) {
  key <- if ("analysis_id" %in% names(rows)) as.character(rows$analysis_id) else as.character(rows$id)
  index <- match(key, roster$key)
  if (anyNA(index) && !"analysis_id" %in% names(rows)) index <- match(key, as.character(roster$id))
  stopifnot(!anyNA(index), all(rows$immune == roster$immune[index]))
  if ("source" %in% names(rows)) stopifnot(all(as.character(rows$source) == roster$source[index]))
  rows[, `:=`(id = roster$key[index], source = roster$source[index])]
  rows
}

weighted_rows <- function(rows, snapshot, omitted = "") {
  z <- rows[source != omitted]
  scope <- rep("main", nrow(z))
  if ("outcome" %in% names(z)) {
    if (nzchar(omitted)) z <- z[outcome != "infection"]
    scope <- ifelse(z$outcome == "infection", "infection", "main")
  }
  keys <- data.table(cohort = scope, imp = z$imp, patient = z$id, arm = z$arm)
  w <- snapshot[keys, on = .(cohort, imp, key = patient, arm)]
  stopifnot(nrow(z) == nrow(w), !anyNA(w$ccw), all(z$source == w$source), all(z$immune == w$immune))
  z[, weight := w$ccw]
  if ("outcome" %in% names(z)) {
    idx <- which(z$outcome == "lymphopenia")
    z[idx, weight := weight * w$alc_factor[idx]]
  }
  z[weight > 0]
}

# 4. Run scenarios and write aggregate results ----
args <- commandArgs(trailingOnly = TRUE)
data_dir <- if (length(args)) args[1] else "data"
output_dir <- if (length(args) >= 2L) args[2] else "sensitivity_results"
choice <- if (length(args) >= 3L) args[3] else "all"
scenarios <- switch(choice,
  all = names(sensitivity_rules),
  truncation = c("none", "p005_p995", "p01_p99", "p025_p975", "p05_p95"),
  leave_one_out = c("p01_p99", grep("^drop_", names(sensitivity_rules), value = TRUE)),
  baseline_only = c("p01_p99", "baseline_only"),
  choice)
if (!all(scenarios %in% names(sensitivity_rules))) stop("Unknown sensitivity scenario: ", choice)
dir.create(output_dir, recursive = TRUE, showWarnings = FALSE)
clinical <- fread(file.path(data_dir, "clinical.csv"), colClasses = c(id = "character"))
labs <- fread(file.path(data_dir, "trajectories.csv"), colClasses = c(id = "character"))
fitted <- sensitivity_weights(data_dir, scenarios)
clinical <- link_patients(clinical, fitted$roster)
labs <- link_patients(labs, fitted$roster)
results <- list()
for (s in scenarios) {
  message("Fitting landmark outcomes: ", s)
  omitted <- if (startsWith(s, "drop_")) sub("^drop_", "", s) else ""
  snapshot <- fitted$weights[scenario == s]
  results[[s]] <- sensitivity_outcomes(weighted_rows(clinical, snapshot, omitted),
    weighted_rows(labs, snapshot, omitted), include_infection = !nzchar(omitted))
}
combine <- function(name) rbindlist(lapply(results, "[[", name), idcol = "scenario")
effects <- combine("clinical")
curves <- combine("curves")
fwrite(fitted$diagnostics, file.path(output_dir, "ccw_diagnostics.csv"))
fwrite(effects, file.path(output_dir, "clinical_effects.csv"))
fwrite(curves, file.path(output_dir, "gee_curves.csv"))
fwrite(curves[day == 7 & contrast %in% c("difference", "difference_of_differences")],
       file.path(output_dir, "gee_day7_contrasts.csv"))
fwrite(combine("tests"), file.path(output_dir, "gee_joint_tests.csv"))
fwrite(combine("counts"), file.path(output_dir, "gee_sample_sizes.csv"))

# Each forest-plot page shows one endpoint; each trajectory page shows one scenario.
forest <- effects[metric %in% c("HR", "RD") & group != "interaction"]
forest[metric == "RD", c("estimate", "lower", "upper") := lapply(.SD, function(x) 100*x),
       .SDcols = c("estimate", "lower", "upper")]
scenario_labels <- c(none = "Untruncated", p005_p995 = "P0.5/P99.5", p01_p99 = "P1/P99 (primary)",
                     p025_p975 = "P2.5/P97.5", p05_p95 = "P5/P95", baseline_only = "Baseline only",
                     drop_MIMIC = "Omit MIMIC", drop_eICU = "Omit eICU", drop_NWICU = "Omit NWICU",
                     drop_SICdb = "Omit SICdb")
forest[, scenario := factor(scenario, levels = rev(scenarios), labels = scenario_labels[rev(scenarios)])]
labels <- c(mortality = "In-hospital mortality", lymphopenia = "Persistent lymphopenia",
            infection = "ICU-acquired infection", nlr = "NLR > 10")
forest[, endpoint := sprintf("%s, day %d", labels[outcome], day)]
pdf(file.path(output_dir, "clinical_forest.pdf"), width = 8, height = 5)
tryCatch({
  for (label in unique(forest$endpoint)) {
    z <- forest[endpoint == label]
    is_hr <- z$metric[1] == "HR"
    print(ggplot(z, aes(estimate, scenario, colour = group)) +
      geom_vline(xintercept = as.integer(is_hr), linetype = 2, colour = "grey60") +
      geom_pointrange(aes(xmin = lower, xmax = upper), orientation = "y", position = position_dodge(.65)) +
      labs(title = label, x = if (is_hr) "Hazard ratio" else "Risk difference (percentage points)",
           y = NULL, colour = NULL) + theme_bw() + theme(legend.position = "bottom"))
  }
}, finally = dev.off())

pdf(file.path(output_dir, "gee_trajectories.pdf"), width = 9, height = 5)
tryCatch({
  for (s in scenarios) {
    z <- curves[scenario == s & contrast %in% c("early", "control")]
    z[, group := factor(group, c("overall", "immunosuppressed", "not_immunosuppressed"))]
    print(ggplot(z, aes(day, estimate, colour = contrast)) + geom_hline(yintercept = 0, colour = "grey80") +
      geom_line() + facet_grid(marker ~ group, scales = "free_y") + theme_bw() +
      scale_colour_manual(values = c(early = "#0072B2", control = "#D55E00")) +
      labs(title = scenario_labels[[s]], x = "Day after sepsis diagnosis", y = "Mean change from baseline", colour = "Strategy"))
  }
}, finally = dev.off())
