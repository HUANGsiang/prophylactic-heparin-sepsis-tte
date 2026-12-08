# 24-hour landmark analysis of early prophylactic heparin
# Rscript Landmark_EN.R data results refit   # build CCW from the diagnosis-time cohorts
# Rscript Landmark_EN.R data results weighted   # use the final weights already in both CSV files
# clinical.csv: imp, id, arm, immune, source, outcome, start, stop, event, competing
# trajectories.csv: imp, id, arm, immune, marker, day, baseline, value
# Both CSVs contain eligible landmark observations. Dates are days since diagnosis; intervals are (start, stop].
# imp = 1-5; arm = 1 for early treatment; immune = 1 for immunosuppression. Outcomes: mortality, lymphopenia, infection, nlr.
# Refit inputs in data/: imputations_main*.rds and imputations_infection*.rds (five native R data frames per list),
# comorbidities_normalized.csv if the five baseline comorbidities are separate, and patient_factors.rds (ALC observation probabilities).
# Use analysis_id or the original main-cohort row number as id. In weighted mode, both CSVs must include weight.

library(data.table)
library(survival)
library(geepack)
library(ggplot2)
library(splines)

args <- commandArgs(trailingOnly = TRUE)
data_dir <- if (length(args) >= 1) args[1] else "data"
output_dir <- if (length(args) >= 2) args[2] else "results"
dir.create(output_dir, recursive = TRUE, showWarnings = FALSE)

# 0. Clone, censor and weight during the 24-hour grace period ----

# Refit on the archived diagnosis-time follow-up (time_28d, death_28d) and first-dose time in hours.
# The baseline predictor 'weight' is body weight; the post-landmark column 'weight' is the analysis weight.
ccw_baseline <- c("age", "sex", "height", "weight", "log_pre_sepsis",
                  "icu_admission_source", "baseline_immunosuppression", "baseline_sofa",
                  "charlson_index", "malignancy", "advanced_liver_disease",
                  "copd", "diabetes", "chronic_kidney_disease")
ccw_predictors <- c(ccw_baseline, "sofa_tv", "mv_tv", "crrt_tv")

# Hourly probability of remaining untreated in the no-early-heparin strategy.
weight_no_early <- function(risk) {
  time_term <- "splines::ns(hour_start, df = 3)"
  training <- risk[fit == TRUE]
  numerator <- glm(reformulate(time_term, "started"), data = training,
                   family = binomial(), na.action = na.fail)
  denominator <- glm(reformulate(c(time_term, ccw_predictors), "started"),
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
weight_early <- function(decision) {
  numerator <- glm(started ~ 1, data = decision, family = binomial())
  denominator <- glm(reformulate(ccw_predictors, "started"), data = decision,
                     family = binomial(), na.action = na.fail)
  stopifnot(numerator$converged, denominator$converged)
  predict(numerator, newdata = decision, type = "response") /
    predict(denominator, newdata = decision, type = "response")
}

# For each strategy, use the last weight of every clone to set the interval-weight limits.
truncate_weights <- function(panel) {
  stopifnot(all(is.finite(panel$ipcw) & panel$ipcw > 0))
  panel[, ipcw := as.numeric(ipcw)]
  setorder(panel, id, arm, tstart)
  terminal <- panel[, .(last_weight = last(ipcw)), by = .(arm, id)]
  limits <- terminal[, .(p01 = quantile(last_weight, .01, type = 7, names = FALSE),
                         p99 = quantile(last_weight, .99, type = 7, names = FALSE)), by = arm]
  setorder(limits, arm)
  for (strategy in 0:1) {
    bounds <- limits[arm == strategy]
    panel[arm == strategy, ipcw := pmin(pmax(ipcw, bounds$p01), bounds$p99)]
  }
  setattr(panel, "truncation", limits)
  panel
}

# Each row of d is one patient in one imputed cohort at diagnosis.
# Arm 0 defers treatment through hour 24. Arm 1 starts treatment by hour 24.
build_ccw_panel <- function(d) {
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
  sofa <- history(sprintf("sofa_%02dh", 1:24), patients$baseline_sofa)
  mv <- history(sprintf("MV_cum_%02dh", 1:24), numeric(n))
  crrt <- history(sprintf("CRRT_cum_%02dh", 1:24), numeric(n))
  covariates_at <- function(ids, hours) {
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
  risk <- weight_no_early(cbind(risk, covariates_at(ids, k)))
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
  decision[, ipcw := weight_early(decision)]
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
  panel <- truncate_weights(panel)
  limits <- attr(panel, "truncation")
  panel <- panel[tstop - tstart > 1e-6]
  setattr(panel, "truncation", limits)
  panel
}

# Refit within each imputation on the two diagnosis-time cohorts.
refit_ccw <- function(data_dir, output_dir) {
  files <- list.files(data_dir, "^imputations_(main|infection)(_[[:alnum:]]+)?[.]rds$", full.names = TRUE)
  comorb_file <- file.path(data_dir, "comorbidities_normalized.csv")
  comorb <- if (file.exists(comorb_file)) fread(comorb_file, colClasses = c(analysis_id = "character"))
  if (!is.null(comorb)) stopifnot(!anyDuplicated(comorb$analysis_id))
  factors <- as.data.table(readRDS(file.path(data_dir, "patient_factors.rds")))
  snapshots <- diagnostics <- list()

  for (cohort in c("main", "infection")) {
    file <- files[startsWith(basename(files), paste0("imputations_", cohort))]
    if (length(file) != 1L) stop("Expected one imputed cohort file for ", cohort)
    completed <- readRDS(file)
    stopifnot(length(completed) == 5L)
    ids <- as.character(completed[[1]]$analysis_id)
    stopifnot(length(ids) == nrow(completed[[1]]), !anyNA(ids), !anyDuplicated(ids))
    if (cohort == "main") main_ids <- ids else stopifnot(all(ids %in% main_ids))

    for (i in seq_along(completed)) {
      d <- as.data.frame(completed[[i]])
      stopifnot(identical(as.character(d$analysis_id), ids))
      missing_cov <- setdiff(ccw_baseline, names(d))
      if (length(missing_cov)) {
        stopifnot(all(missing_cov %in% names(comorb)))
        rows <- match(ids, comorb$analysis_id)
        stopifnot(!anyNA(rows))
        d[missing_cov] <- as.data.frame(comorb[rows, ..missing_cov])
      }
      panel <- build_ccw_panel(d)
      snapshot <- copy(panel[tstart == 1 & tstop > 1])
      actual_arm <- as.integer(!is.na(d$sc_heparin_start_hours) & d$sc_heparin_start_hours <= 24)
      stopifnot(!anyDuplicated(snapshot$id), all(snapshot$arm == actual_arm[snapshot$id]))
      index <- paste(cohort, i)
      bounds <- copy(attr(panel, "truncation"))
      diagnostics[[index]] <- bounds[, .(cohort, imp = i, arm, n_at_diagnosis = nrow(d),
                                         n_compatible_after_24h = tabulate(snapshot$arm + 1L, 2L)[arm + 1L],
                                         p01, p99)]

      # Normalize the original ALC observation factors before landmark selection.
      multiplier <- rep(1, nrow(d))
      if (cohort == "main") {
        f <- factors[imp == i][order(id)]
        stopifnot(identical(as.integer(f$id), seq_len(nrow(d))), all(f$arm == actual_arm))
        if ("analysis_id" %in% names(f)) stopifnot(identical(as.character(f$analysis_id), ids))
        if ("source" %in% names(f)) stopifnot(all(as.character(f$source) == as.character(d$source)))
        final_weights <- panel[arm == actual_arm[id], .(w = last(ipcw)), by = id][order(id)]
        stopifnot(identical(as.integer(final_weights$id), seq_len(nrow(d))))
        in_window <- which(f$window)
        observed <- as.integer(f$measured[in_window]) / f$p_used[in_window]
        w <- final_weights$w[in_window]
        multiplier[in_window] <- observed * sum(w) / sum(w * observed)
        stopifnot(all(is.finite(multiplier) & multiplier >= 0))
      }
      snapshots[[index]] <- snapshot[, .(cohort, imp = i, key = ids[id], arm,
          source = as.character(source), immune = as.integer(as.character(d$baseline_immunosuppression[id])),
          ccw = ipcw, alc_factor = multiplier[id])]
    }
    rm(completed, panel, d)
    invisible(gc())
  }
  fwrite(rbindlist(diagnostics), file.path(output_dir, "ccw_truncation.csv"))
  list(weights = rbindlist(snapshots), main_ids = main_ids)
}

# Attach the compatible clone to the existing endpoint rows and paired measurements.
apply_ccw <- function(tab, fitted) {
  ids <- if ("analysis_id" %in% names(tab)) as.character(tab$analysis_id) else as.character(tab$id)
  if (!all(ids %in% fitted$main_ids)) {
    index <- match(ids, as.character(seq_along(fitted$main_ids)))
    if (anyNA(index)) stop("Use analysis_id or the original main-cohort row number as id.")
    ids <- fitted$main_ids[index]
  }
  cohort <- rep("main", nrow(tab))
  if ("outcome" %in% names(tab)) cohort[tab$outcome == "infection"] <- "infection"
  keys <- data.table(cohort, imp = tab$imp, key_id = ids, arm = tab$arm)
  w <- fitted$weights[keys, on = .(cohort, imp, key = key_id, arm)]
  stopifnot(nrow(w) == nrow(tab), !anyNA(w$ccw), all(w$immune == tab$immune))
  if ("source" %in% names(tab)) stopifnot(all(w$source == tab$source))
  tab[, weight := w$ccw]
  if ("outcome" %in% names(tab)) {
    alc <- which(tab$outcome == "lymphopenia")
    tab[alc, weight := weight * w$alc_factor[alc]]
  }
  tab[weight > 0]
}

# Select the estimation cohort before attaching weights to eligible landmark outcomes.
mode <- if (length(args) >= 3L) match.arg(args[3L], c("refit", "weighted")) else {
  if (length(list.files(data_dir, "^imputations_(main|infection).*[.]rds$"))) "refit" else "weighted"
}
clinical <- fread(file.path(data_dir, "clinical.csv"), colClasses = c(id = "character"))
labs <- fread(file.path(data_dir, "trajectories.csv"), colClasses = c(id = "character"))
if (mode == "refit") {
  fitted_ccw <- refit_ccw(data_dir, output_dir)
  clinical <- apply_ccw(clinical, fitted_ccw)
  labs <- apply_ccw(labs, fitted_ccw)
} else {
  message("Using final weights supplied in clinical.csv and trajectories.csv.")
  if (!all(vapply(list(clinical, labs), function(x) "weight" %in% names(x), logical(1)))) {
    stop("Provide the pre-landmark CCW inputs for refit mode or add the final weight to both CSVs.")
  }
}
stopifnot(all(is.finite(clinical$weight) & clinical$weight > 0),
          all(is.finite(labs$weight) & labs$weight > 0))

# 1. Weighted hazard ratios ----

stopifnot(setequal(clinical$imp, 1:5), all(clinical$start >= 1), all(clinical$stop > clinical$start))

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

hr_window <- function(endpoint, horizon) {
  z <- clinical[outcome == endpoint & start < horizon]
  z[, event := as.integer(event == 1 & stop <= horizon)]
  z[, stop := pmin(stop, horizon)]
  fits <- z[, by_immune(.SD, cox_effect, "HR"), by = imp]
  fits[, pool_clinical(q, u, n, exp), by = group][, `:=`(outcome = endpoint, day = horizon)]
}

clinical_hr <- rbindlist(Map(hr_window, c("mortality", "mortality", "lymphopenia", "infection"),
                             c(7, 28, 4, 28)))
fwrite(clinical_hr, file.path(output_dir, "clinical_hr.csv"))

# 2. Absolute risks and risk differences ----
curve_at <- function(z, horizon, mortality) {
  # Death risk uses Kaplan-Meier; day 7 NLR uses Aalen-Johansen with competing events.
  z$status <- if (mortality) z$event else factor(z$event + 2L * z$competing, 0:2,
                                                c("censored", "target", "competing"))
  fit <- survfit(Surv(start, stop, status) ~ 1, data = z, weights = weight, id = id,
                 model = TRUE, timefix = mortality)
  at <- summary(fit, times = horizon)
  score <- residuals(fit, times = horizon, collapse = TRUE, weighted = TRUE)
  risk <- if (mortality) 1 - at$surv else at$pstate[, "target"]
  influence <- if (mortality) -score[, 1] else score[, "target"]
  list(risk = as.numeric(risk), influence = setNames(as.numeric(influence), rownames(score)))
}

arm_risk <- function(z, members, arm_value, horizon, mortality) {
  risk <- 0
  score <- numeric(nrow(members))
  for (s in unique(members$block)) {
    idx <- which(members$block == s)
    result <- curve_at(z[arm == arm_value & block == s], horizon, mortality)
    mass <- length(idx) / nrow(members)
    risk <- risk + mass * result$risk
    selected <- match(names(result$influence), members$id)
    score[selected] <- score[selected] + mass * result$influence
    score[idx] <- score[idx] + result$risk / nrow(members)
  }
  list(risk = risk, score = score - risk / nrow(members))
}

risk_effects <- function(z, horizon, mortality) {
  # Standardize mortality risks to the database mix within this population.
  members <- unique(z[, .(id, block)])
  arms <- lapply(0:1, function(a) arm_risk(z, members, a, horizon, mortality))
  risks <- vapply(arms, `[[`, numeric(1), "risk")
  variances <- vapply(arms, function(a) sum(a$score^2), numeric(1))
  estimates <- if (mortality) qlogis(risks) else risks
  if (mortality) variances <- variances / (risks * (1 - risks))^2
  # Pair arm-specific influence values by patient before forming the risk difference.
  data.table(metric = c("risk_control", "risk_early", "RD"), n = nrow(members),
             q = c(estimates, diff(risks)), u = c(variances, sum((arms[[2]]$score - arms[[1]]$score)^2)))
}

risk_window <- function(endpoint, horizon) {
  mortality <- endpoint == "mortality"
  z <- clinical[outcome == endpoint]
  z[, block := if (mortality) source else "pooled"]
  estimate <- function(rows) risk_effects(rows, horizon, mortality)
  fits <- z[, by_immune(.SD, estimate, "RD"), by = imp]
  fits[, {
    if (metric[1] == "RD") pool_clinical(q, u, n)
    else if (mortality) {
      pooled <- pool_clinical(q, u, n, plogis)
      pooled$p <- NA_real_
      pooled
    } else list(estimate = mean(q), lower = NA_real_, upper = NA_real_, p = NA_real_)
  }, by = .(group, metric)][, `:=`(outcome = endpoint, day = horizon)]
}

absolute_risks <- rbindlist(Map(risk_window, c("mortality", "mortality", "nlr"), c(7, 28, 7)))
fwrite(absolute_risks, file.path(output_dir, "absolute_risks.csv"))

# 3. ALC and NLR trajectories after the 24-hour landmark ----

stopifnot(!anyNA(labs[, .(imp, id, arm, immune, marker, day, baseline, value, weight)]),
          all(labs$arm %in% 0:1), all(labs$immune %in% 0:1), all(labs$day %in% 2:7),
          all(is.finite(labs$weight) & labs$weight > 0), !anyDuplicated(labs, by = c("imp", "id", "marker", "day")))
labs[, change := value - baseline]
labs[, cluster := match(id, unique(id))]
setorder(labs, imp, cluster, day)

# Pool pointwise mean changes and treatment differences across imputations.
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

# D1 tests compare the full treatment curves and their time-varying components by immune status.
gee_d1 <- function(fits, terms) {
  q <- sapply(fits, function(f) f$beta[terms])
  u <- Reduce("+", lapply(fits, function(f) f$cov[terms, terms])) / length(fits)
  k <- nrow(q)
  r <- max(0, (1 + 1 / ncol(q)) * sum(diag(solve(u, cov(t(q))))) / k)
  Fstat <- drop(crossprod(rowMeans(q), solve(u, rowMeans(q)))) / (k * (1 + r))
  t <- k * (ncol(q) - 1)
  df <- if (r == 0) Inf else 4 + (t - 4) * (1 + (1 - 2 / t) / r)^2
  data.table(F = Fstat, df1 = k, df2 = df, p = pf(Fstat, k, df, lower.tail = FALSE))
}

overall <- change ~ arm * ns(day, knots = c(11/3, 16/3), Boundary.knots = c(2, 7))
interaction_model <- update(overall, . ~ . * immune)
days <- seq(2, 7, length.out = 101)
curves <- tests <- list()

for (biomarker in c("ALC", "NLR")) {
  parts <- split(labs[marker == biomarker], by = "imp")
  stopifnot(identical(sort(names(parts)), as.character(1:5)))
  for (model in c("overall", "interaction")) {
    formula <- if (model == "overall") overall else interaction_model
    # Fit a weighted Gaussian GEE with an independence working correlation and patient-level robust SEs.
    fits <- lapply(parts, function(d) {
      fit <- geeglm(formula, data = d, id = cluster, weights = weight, family = gaussian(),
                    corstr = "independence", std.err = "san.se")
      stopifnot(fit$geese$error == 0)
      list(beta = coef(fit), cov = vcov(fit))
    })
    strata <- if (model == "overall") c(Overall = 0) else c(Immunosuppressed = 1, Nonimmunosuppressed = 0)
    for (group in names(strata)) {
      design <- function(arm) model.matrix(delete.response(terms(formula)),
        data.frame(day = days, arm = arm, immune = strata[[group]]))
      control <- design(0)
      early <- design(1)
      contrasts <- list(Control = control, Early = early, Early_minus_control = early - control)
      for (label in names(contrasts)) {
        result <- gee_contrast(fits, contrasts[[label]])
        curves[[length(curves) + 1L]] <- result[, .(marker = biomarker, group, day = days,
                                                     contrast = label, estimate, lower, upper, p)]
      }
    }
    if (model == "interaction") {
      nm <- names(fits[[1]]$beta)
      joint <- which(grepl("arm", nm) & grepl("immune", nm))
      test <- rbindlist(list(full_curve = gee_d1(fits, joint),
                             change_over_time = gee_d1(fits, joint[grepl("ns\\(", nm[joint])])),
                        idcol = "test")
      tests[[biomarker]] <- test
    }
  }
}
curves <- rbindlist(curves)
fwrite(curves[day %in% 2:7], file.path(output_dir, "gee_daily.csv"))
fwrite(rbindlist(tests, idcol = "marker"), file.path(output_dir, "gee_interactions.csv"))
plot_data <- curves[contrast != "Early_minus_control"]
plot_data[, group := factor(group, c("Overall", "Immunosuppressed", "Nonimmunosuppressed"))]
p <- ggplot(plot_data, aes(day, estimate, colour = contrast, fill = contrast)) +
  geom_ribbon(aes(ymin = lower, ymax = upper), alpha = .15, colour = NA) +
  geom_line() + facet_grid(marker ~ group, scales = "free_y") + theme_bw() +
  labs(x = "Day after sepsis diagnosis", y = "Mean change from baseline", colour = "Strategy", fill = "Strategy")
ggsave(file.path(output_dir, "gee_trajectories.pdf"), p, width = 9, height = 5)

# 4. Clinical outcome forest plot ----
plot_rows <- rbind(
  clinical_hr[, .(outcome, day, group, estimate, lower, upper, measure = "Hazard ratio")],
  absolute_risks[metric == "RD", .(outcome, day, group, estimate = 100 * estimate,
                                  lower = 100 * lower, upper = 100 * upper,
                                  measure = "Risk difference (percentage points)")]
)[group != "interaction"]
labels <- c(mortality = "In-hospital mortality", lymphopenia = "Persistent lymphopenia",
            infection = "ICU-acquired infection", nlr = "NLR > 10")
plot_rows[, endpoint := sprintf("%s, day %d", labels[outcome], day)]
plot_rows[, population := factor(group, c("overall", "immunosuppressed", "not_immunosuppressed"),
                                 c("Overall", "Immunosuppressed", "Nonimmunosuppressed"))]
refs <- unique(plot_rows[, .(measure, null = as.integer(measure == "Hazard ratio"))])
forest <- ggplot(plot_rows, aes(estimate, endpoint, colour = population)) +
  geom_vline(data = refs, aes(xintercept = null), linetype = 2, colour = "grey60") +
  geom_pointrange(aes(xmin = lower, xmax = upper), position = position_dodge(width = .65),
                  orientation = "y") +
  facet_wrap(~ measure, scales = "free", ncol = 1) + theme_bw() +
  labs(x = NULL, y = NULL, colour = NULL) + theme(legend.position = "bottom")
ggsave(file.path(output_dir, "clinical_forest.pdf"), forest, width = 8, height = 6)
