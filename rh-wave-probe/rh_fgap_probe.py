"""Exploratory numerical probe: windowed zeta statistics on a t-grid (fgap). EXPLORATORY PROBE — proves nothing."""

from __future__ import annotations

import argparse
import json
import math
import os
import time
from dataclasses import dataclass
from multiprocessing import Pool

import mpmath as mp
import numpy as np
from scipy import optimize
from scipy import stats

mp.mp.dps = 15

T0, T1 = 10.0, 2000.0
H_FINE = 1.0 / 32.0
H_COARSE = 1.0 / 16.0
CACHE_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".cache")
CACHE_S = os.path.join(CACHE_DIR, "fgap_S_h32_10_2000.npy")

R_REQUIRED = (10, 50, 200, 1000)
R_FIT = (10, 20, 50, 100, 200, 500, 1000)
EULER_GAMMA = float(mp.euler)
FLAGS: list[str] = []


def flag(msg: str) -> None:
    line = f"FLAG: {msg}"
    FLAGS.append(line)
    print(line, flush=True)


def phi_window(x: np.ndarray) -> np.ndarray:
    out = np.zeros_like(x, dtype=np.float64)
    m = (x >= 1.0) & (x <= 2.0)
    out[m] = np.sin(math.pi * (x[m] - 1.0)) ** 2
    return out


def make_t_grid(h: float) -> np.ndarray:
    n = int(round((T1 - T0) / h))
    return T0 + np.arange(n + 1, dtype=np.float64) * h


def _siegelz_sq(t: float) -> float:
    return float(mp.siegelz(t) ** 2)


def _eval_S_chunk(ts: list[float]) -> list[float]:
    mp.mp.dps = 15
    return [_siegelz_sq(t) for t in ts]


def load_or_compute_S(n_procs: int) -> tuple[np.ndarray, np.ndarray]:
    os.makedirs(CACHE_DIR, exist_ok=True)
    t_fine = make_t_grid(H_FINE)
    if os.path.isfile(CACHE_S):
        S = np.load(CACHE_S)
        if S.shape != t_fine.shape:
            flag(f"cache shape mismatch {S.shape} vs {t_fine.shape}; recomputing")
        else:
            return t_fine, S
    ts = t_fine.tolist()
    chunk = max(1, (len(ts) + n_procs - 1) // n_procs)
    chunks = [ts[i : i + chunk] for i in range(0, len(ts), chunk)]
    with Pool(processes=n_procs) as pool:
        parts = pool.map(_eval_S_chunk, chunks)
    S = np.array([v for part in parts for v in part], dtype=np.float64)
    np.save(CACHE_S, S)
    return t_fine, S


def g_from_S(t: np.ndarray, S: np.ndarray) -> np.ndarray:
    return S / (0.25 + t * t)


def trapz_range(
    t: np.ndarray, y: np.ndarray, t_lo: float, t_hi: float, w: np.ndarray | None
) -> float:
    m = (t >= t_lo) & (t <= t_hi)
    if not np.any(m):
        return 0.0
    tt = t[m]
    yy = y[m]
    ww = np.ones_like(tt) if w is None else w[m]
    integrand = ww * yy
    if len(tt) < 2:
        return float(integrand[0] * (t_hi - t_lo))
    return float(np.trapezoid(integrand, tt))


def pred_integrand(t: np.ndarray) -> np.ndarray:
    return np.log(t / (2 * math.pi)) + 2 * EULER_GAMMA


def window_integrals(
    t: np.ndarray, S: np.ndarray, R: float, use_hann: bool
) -> dict[str, float]:
    g = g_from_S(t, S)
    g2 = g * g
    S2 = S * S
    pred = pred_integrand(t)
    logt4 = np.log(t) ** 4
    if use_hann:
        phi_w = phi_window(t / R)
        mass_g2 = trapz_range(t, g2, R, 2 * R, phi_w)
        norm_phi = trapz_range(t, np.ones_like(t), R, 2 * R, phi_w)
        num_A = trapz_range(t, S, R, 2 * R, phi_w)
        num_M4 = trapz_range(t, S2, R, 2 * R, phi_w)
        num_pred = trapz_range(t, pred, R, 2 * R, phi_w)
        num_log4 = trapz_range(t, logt4, R, 2 * R, phi_w)
    else:
        mass_g2 = trapz_range(t, g2, R, 2 * R, None)
        norm_phi = trapz_range(t, np.ones_like(t), R, 2 * R, None)
        num_A = trapz_range(t, S, R, 2 * R, None)
        num_M4 = trapz_range(t, S2, R, 2 * R, None)
        num_pred = trapz_range(t, pred, R, 2 * R, None)
        num_log4 = trapz_range(t, logt4, R, 2 * R, None)
    if norm_phi <= 0:
        flag(f"zero window norm at R={R}")
        norm_phi = float("nan")
    A = num_A / norm_phi if norm_phi > 0 else float("nan")
    A_pred = num_pred / norm_phi if norm_phi > 0 else float("nan")
    M4 = num_M4 / norm_phi if norm_phi > 0 else float("nan")
    M4_lo = (num_log4 / norm_phi) / (2 * math.pi**2) if norm_phi > 0 else float("nan")
    return {
        "L2_g2": mass_g2,
        "norm_phi": norm_phi,
        "A": A,
        "A_pred": A_pred,
        "M4": M4,
        "M4_leading": M4_lo,
    }


def refine_max_S(t: np.ndarray, S: np.ndarray, R: float) -> tuple[float, float, float]:
    m = (t >= R) & (t <= 2 * R)
    if not np.any(m):
        flag(f"empty bracket for max S at R={R}")
        return float("nan"), float("nan"), float("nan")
    tt = t[m]
    ss = S[m]
    j = int(np.argmax(ss))
    t0 = float(tt[j])
    grid_max = float(ss[j])
    lo = max(R, t0 - H_FINE)
    hi = min(2 * R, t0 + H_FINE)

    def neg_siegel(tval: float) -> float:
        return -_siegelz_sq(tval)

    try:
        res = optimize.minimize_scalar(
            neg_siegel,
            bounds=(lo, hi),
            method="bounded",
            options={"xatol": 1e-10},
        )
        if not res.success:
            flag(f"minimize_scalar failed at R={R}: {res.message}")
            return grid_max, t0, grid_max
        refined = float(-res.fun)
        if refined < grid_max - 1e-9:
            flag(
                f"refined max S {refined:.6g} < grid max {grid_max:.6g} - 1e-9 at R={R}"
            )
        return refined, float(res.x), grid_max
    except Exception as e:
        flag(f"minimize_scalar exception at R={R}: {e}")
        return grid_max, t0, grid_max


@dataclass
class ErrNum:
    value: float
    abs_err: float
    rel_err: float

def combine_quadrature(val_f: float, val_c: float) -> tuple[float, float]:
    abs_e = abs(val_f - val_c) + 1e-15 * abs(val_f)
    rel_e = abs_e / max(abs(val_f), 1e-300)
    return abs_e, rel_e


TMAX_ABS_ERR = 1e-9


def fmt_val(x: float) -> str:
    if math.isnan(x):
        return "nan"
    ax = abs(x)
    if ax >= 1000 or (ax > 0 and ax < 1e-4):
        return f"{x:.6e}"
    if ax >= 10:
        return f"{x:.5f}"
    return f"{x:.6f}"


def fmt_err_pair(abs_e: float, rel_e: float) -> str:
    return f"{abs_e:.1e}/{rel_e:.1e}"


@dataclass
class FitResult:
    name: str
    param: float
    param_se: float
    ci95_lo: float
    ci95_hi: float
    intercept: float
    rms_resid: float
    n: int


def ols_log_model(
    R: np.ndarray, y: np.ndarray, x_transform
) -> tuple[float, float, float, float, int]:
    """Returns intercept, slope, slope_se, rms_resid_log, n."""
    y = np.asarray(y, dtype=np.float64)
    R = np.asarray(R, dtype=np.float64)
    m = y > 0
    R, y = R[m], y[m]
    n = len(R)
    if n < 3:
        flag(f"fit with n={n} < 3")
        return float("nan"), float("nan"), float("nan"), float("nan"), n
    x = x_transform(R)
    ly = np.log(y)
    X = np.column_stack([np.ones(n), x])
    beta_hat, residuals, rank, s = np.linalg.lstsq(X, ly, rcond=None)
    if rank < 2:
        flag("rank-deficient design matrix in fit")
        return float("nan"), float("nan"), float("nan"), float("nan"), n
    ly_hat = X @ beta_hat
    resid = ly - ly_hat
    dof = n - 2
    if dof <= 0:
        rss = float(np.sum(resid**2))
        rms = math.sqrt(rss / max(n, 1))
        return float(beta_hat[0]), float(beta_hat[1]), float("nan"), rms, n
    rss = float(np.sum(resid**2))
    rms = math.sqrt(rss / dof)
    try:
        cov = rss / dof * np.linalg.inv(X.T @ X)
        se_slope = math.sqrt(cov[1, 1])
    except np.linalg.LinAlgError:
        flag("covariance inversion failed in fit")
        se_slope = float("nan")
    return float(beta_hat[0]), float(beta_hat[1]), se_slope, rms, n


def student_t_crit_95(df: int) -> float:
    if df <= 0:
        return float("nan")
    return float(stats.t.ppf(0.975, df))


def fit_power(R: np.ndarray, y: np.ndarray) -> FitResult:
    c, beta, se, rms, n = ols_log_model(R, y, lambda r: np.log(r))
    df = n - 2
    tc = student_t_crit_95(df)
    lo = beta - tc * se if se == se else float("nan")
    hi = beta + tc * se if se == se else float("nan")
    return FitResult("power R^beta", beta, se, lo, hi, c, rms, n)


def fit_log_power(R: np.ndarray, y: np.ndarray) -> FitResult:
    c, kappa, se, rms, n = ols_log_model(R, y, lambda r: np.log(np.log(r)))
    df = n - 2
    tc = student_t_crit_95(df)
    lo = kappa - tc * se if se == se else float("nan")
    hi = kappa + tc * se if se == se else float("nan")
    return FitResult("log-power (log R)^kappa", kappa, se, lo, hi, c, rms, n)


def run_fits(
    label: str, R_vals: tuple[int, ...], series: dict[int, float]
) -> dict:
    R = np.array(R_vals, dtype=np.float64)
    y = np.array([series[r] for r in R_vals], dtype=np.float64)
    fp = fit_power(R, y)
    fl = fit_log_power(R, y)
    better = "power" if fp.rms_resid < fl.rms_resid else "log-power"
    if fp.rms_resid == fl.rms_resid or (math.isnan(fp.rms_resid) or math.isnan(fl.rms_resid)):
        factor = float("nan")
    else:
        r_lo, r_hi = min(fp.rms_resid, fl.rms_resid), max(fp.rms_resid, fl.rms_resid)
        factor = r_hi / r_lo if r_lo > 0 else float("nan")
    beta_contains_0 = (
        fp.ci95_lo <= 0 <= fp.ci95_hi if fp.ci95_lo == fp.ci95_lo else None
    )
    return {
        "label": label,
        "n_points": len(R_vals),
        "power": fp,
        "log_power": fl,
        "better_model": better,
        "rms_ratio": factor,
        "beta_ci_contains_0": beta_contains_0,
        "R": R_vals,
        "y": {int(r): float(series[r]) for r in R_vals},
    }


def fit_to_json(fr: FitResult) -> dict:
    return {
        "name": fr.name,
        "param": fr.param,
        "param_se": fr.param_se,
        "ci95_lo": fr.ci95_lo,
        "ci95_hi": fr.ci95_hi,
        "intercept_log": fr.intercept,
        "rms_residual_log": fr.rms_resid,
        "n": fr.n,
    }


def main() -> None:
    t_start = time.perf_counter()
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=2)
    args = ap.parse_args()
    n_procs = max(1, args.procs)

    print("EXPLORATORY PROBE — proves nothing", flush=True)
    print(flush=True)

    t_fine, S_fine = load_or_compute_S(n_procs)
    S_coarse = S_fine[::2]
    t_coarse = t_fine[::2]

    rows: list[dict] = []
    val_hdr = (
        "   R rq   L2_Hann     L2_sharp    R3*L2      A(R)    A_pred   A/Apred "
        "M4(R)     M4_lo     max_S      t_max    mx/logR2 mx/sqrtR"
    )
    err_hdr = (
        "   R rq   L2_Hann     L2_sharp    R3*L2      A(R)    A_pred   A/Apred "
        "M4(R)     M4_lo     max_S      t_max    mx/logR2 mx/sqrtR  (abs/rel quad err)"
    )
    print("Per-R values:")
    print(val_hdr)

    for R in R_FIT:
        req = "Y" if R in R_REQUIRED else "."
        hann_f = window_integrals(t_fine, S_fine, float(R), True)
        hann_c = window_integrals(t_coarse, S_coarse, float(R), True)
        sharp_f = window_integrals(t_fine, S_fine, float(R), False)
        sharp_c = window_integrals(t_coarse, S_coarse, float(R), False)

        L2_h, L2_h_c = hann_f["L2_g2"], hann_c["L2_g2"]
        L2_s, L2_s_c = sharp_f["L2_g2"], sharp_c["L2_g2"]
        R3L2_f, R3L2_c = (R**3) * L2_h, (R**3) * L2_h_c

        A, A_c = hann_f["A"], hann_c["A"]
        Ap, Ap_c = hann_f["A_pred"], hann_c["A_pred"]
        ratio_f = A / Ap if Ap == Ap and Ap != 0 else float("nan")
        ratio_c = A_c / Ap_c if Ap_c == Ap_c and Ap_c != 0 else float("nan")

        M4, M4_c = hann_f["M4"], hann_c["M4"]
        M4lo, M4lo_c = hann_f["M4_leading"], hann_c["M4_leading"]

        maxS, t_max, _ = refine_max_S(t_fine, S_fine, float(R))
        maxS_c, _, _ = refine_max_S(t_coarse, S_coarse, float(R))

        logR = math.log(R)
        sqR = math.sqrt(R)
        mx_l2_f = maxS / (logR**2) if maxS == maxS else float("nan")
        mx_l2_c = maxS_c / (logR**2) if maxS_c == maxS_c else float("nan")
        mx_sr_f = maxS / sqR if maxS == maxS else float("nan")
        mx_sr_c = maxS_c / sqR if maxS_c == maxS_c else float("nan")

        ae_L2, re_L2 = combine_quadrature(L2_h, L2_h_c)
        ae_L2s, re_L2s = combine_quadrature(L2_s, L2_s_c)
        ae_R3, re_R3 = combine_quadrature(R3L2_f, R3L2_c)
        ae_A, re_A = combine_quadrature(A, A_c)
        ae_Ap, re_Ap = combine_quadrature(Ap, Ap_c)
        ae_ratio, re_ratio = combine_quadrature(ratio_f, ratio_c)
        ae_M4, re_M4 = combine_quadrature(M4, M4_c)
        ae_M4lo, re_M4lo = combine_quadrature(M4lo, M4lo_c)
        ae_max, re_max = combine_quadrature(maxS, maxS_c)
        ae_tmax, re_tmax = TMAX_ABS_ERR, TMAX_ABS_ERR / max(abs(t_max), 1e-300)
        ae_ml2, re_ml2 = combine_quadrature(mx_l2_f, mx_l2_c)
        ae_msr, re_msr = combine_quadrature(mx_sr_f, mx_sr_c)

        vals = [
            L2_h,
            L2_s,
            R3L2_f,
            A,
            Ap,
            ratio_f,
            M4,
            M4lo,
            maxS,
            t_max,
            mx_l2_f,
            mx_sr_f,
        ]
        vline = f" {R:4d} {req:>2s} " + " ".join(f"{fmt_val(v):>11s}" for v in vals)
        print(vline)

        err_pairs = [
            (ae_L2, re_L2),
            (ae_L2s, re_L2s),
            (ae_R3, re_R3),
            (ae_A, re_A),
            (ae_Ap, re_Ap),
            (ae_ratio, re_ratio),
            (ae_M4, re_M4),
            (ae_M4lo, re_M4lo),
            (ae_max, re_max),
            (ae_tmax, re_tmax),
            (ae_ml2, re_ml2),
            (ae_msr, re_msr),
        ]
        rows.append(
            {
                "R": R,
                "required": R in R_REQUIRED,
                "values": {
                    "L2_hann": L2_h,
                    "L2_sharp": L2_s,
                    "R3_L2_hann": R3L2_f,
                    "A": A,
                    "A_pred": Ap,
                    "A_ratio": ratio_f,
                    "M4": M4,
                    "M4_leading": M4lo,
                    "max_S": maxS,
                    "t_max": t_max,
                    "max_S_over_logR2": mx_l2_f,
                    "max_S_over_sqrtR": mx_sr_f,
                },
                "quadrature_errors_abs": {
                    k: e[0]
                    for k, e in zip(
                        [
                            "L2_hann",
                            "L2_sharp",
                            "R3_L2_hann",
                            "A",
                            "A_pred",
                            "A_ratio",
                            "M4",
                            "M4_leading",
                            "max_S",
                            "t_max",
                            "max_S_over_logR2",
                            "max_S_over_sqrtR",
                        ],
                        err_pairs,
                    )
                },
                "quadrature_errors_rel": {
                    k: e[1]
                    for k, e in zip(
                        [
                            "L2_hann",
                            "L2_sharp",
                            "R3_L2_hann",
                            "A",
                            "A_pred",
                            "A_ratio",
                            "M4",
                            "M4_leading",
                            "max_S",
                            "t_max",
                            "max_S_over_logR2",
                            "max_S_over_sqrtR",
                        ],
                        err_pairs,
                    )
                },
                "L2_hann": ErrNum(L2_h, ae_L2, re_L2).__dict__,
                "L2_sharp": ErrNum(L2_s, ae_L2s, re_L2s).__dict__,
                "R3_L2_hann": ErrNum(R3L2_f, ae_R3, re_R3).__dict__,
                "A": ErrNum(A, ae_A, re_A).__dict__,
                "A_pred": ErrNum(Ap, ae_Ap, re_Ap).__dict__,
                "A_ratio": ErrNum(ratio_f, ae_ratio, re_ratio).__dict__,
                "M4": ErrNum(M4, ae_M4, re_M4).__dict__,
                "M4_leading": ErrNum(M4lo, ae_M4lo, re_M4lo).__dict__,
                "max_S": ErrNum(maxS, ae_max, re_max).__dict__,
                "t_max": ErrNum(t_max, ae_tmax, re_tmax).__dict__,
                "max_S_over_logR2": ErrNum(mx_l2_f, ae_ml2, re_ml2).__dict__,
                "max_S_over_sqrtR": ErrNum(mx_sr_f, ae_msr, re_msr).__dict__,
            }
        )

    print()
    print("Per-R quadrature errors (abs/rel):")
    print(err_hdr)
    for row, R in zip(rows, R_FIT):
        req = "Y" if R in R_REQUIRED else "."
        keys = [
            "L2_hann",
            "L2_sharp",
            "R3_L2_hann",
            "A",
            "A_pred",
            "A_ratio",
            "M4",
            "M4_leading",
            "max_S",
            "t_max",
            "max_S_over_logR2",
            "max_S_over_sqrtR",
        ]
        err_cells = [
            fmt_err_pair(row["quadrature_errors_abs"][k], row["quadrature_errors_rel"][k])
            for k in keys
        ]
        line = f" {R:4d} {req:>2s} " + " ".join(f"{c:>13s}" for c in err_cells)
        print(line)

    series_defs = [
        ("A(R)", {r["R"]: r["A"]["value"] for r in rows}),
        ("M4(R)", {r["R"]: r["M4"]["value"] for r in rows}),
        ("max S", {r["R"]: r["max_S"]["value"] for r in rows}),
        ("R^3*L2(Hann)", {r["R"]: r["R3_L2_hann"]["value"] for r in rows}),
    ]

    all_fits: dict = {}
    print()
    print("Fit tables (log-space OLS; 95% CI = Student t on n-2 dof):")
    for name, ser in series_defs:
        for tag, Rset in (("n=4 required R", R_REQUIRED), ("n=7 extended R", R_FIT)):
            print()
            print(f"=== {name} — {tag} ===")
            fr = run_fits(name, Rset, ser)
            all_fits[f"{name}|{tag}"] = {
                "power": fit_to_json(fr["power"]),
                "log_power": fit_to_json(fr["log_power"]),
                "better_model": fr["better_model"],
                "rms_ratio": fr["rms_ratio"],
                "beta_ci_contains_0": fr["beta_ci_contains_0"],
            }
            p, lp = fr["power"], fr["log_power"]
            print(
                f"  Power law log y = c + beta log R:  beta={p.param:.6g} ± {p.param_se:.3g}, "
                f"95% CI [{p.ci95_lo:.6g}, {p.ci95_hi:.6g}], RMS resid (log)={p.rms_resid:.6g}, n={p.n}"
            )
            print(
                f"  Log-power log y = c + kappa log(log R): kappa={lp.param:.6g} ± {lp.param_se:.3g}, "
                f"95% CI [{lp.ci95_lo:.6g}, {lp.ci95_hi:.6g}], RMS resid (log)={lp.rms_resid:.6g}, n={lp.n}"
            )
            print(
                f"  Smaller RMS: {fr['better_model']} (ratio {fr['rms_ratio']:.4g}); "
                f"95% CI for beta contains 0: {fr['beta_ci_contains_0']}"
            )
            if name == "A(R)":
                diffs = []
                for r in Rset:
                    row = next(x for x in rows if x["R"] == r)
                    diffs.append(row["A"]["value"] - row["A_pred"]["value"])
                rms_ap = math.sqrt(np.mean(np.array(diffs) ** 2))
                print(f"  RMS(A - A_pred) over this R set (no free params): {rms_ap:.6g}")
                all_fits[f"{name}|{tag}"]["rms_A_minus_Apred"] = rms_ap

    fit4_A = all_fits["A(R)|n=4 required R"]
    fit4_max = all_fits["max S|n=4 required R"]
    beta_A = fit4_A["power"]["param"]
    ci_A = (fit4_A["power"]["ci95_lo"], fit4_A["power"]["ci95_hi"])
    beta_max = fit4_max["power"]["param"]
    ci_max = (fit4_max["power"]["ci95_lo"], fit4_max["power"]["ci95_hi"])

    upper_beta_exclude = fit4_A["power"]["ci95_hi"]

    meanval_checks: list[tuple[int, float]] = []
    for row in rows:
        if row["R"] >= 50:
            r = row["A_ratio"]["value"]
            if r == r:
                meanval_checks.append((row["R"], abs(r - 1.0)))
    max_dev_R, max_dev = max(meanval_checks, key=lambda x: x[1])
    ratio_1000 = next(x["A_ratio"]["value"] for x in rows if x["R"] == 1000)
    dev_1000 = abs(ratio_1000 - 1.0)

    print()
    print("VERDICT")
    print("EXPLORATORY PROBE — proves nothing.")
    print(
        f"Fitted beta for windowed average A(R) (n=4 power law): "
        f"beta = {beta_A:.6g}, 95% CI [{ci_A[0]:.6g}, {ci_A[1]:.6g}]."
    )
    print(
        f"Fitted beta for max S on [R,2R] (n=4 power law): "
        f"beta = {beta_max:.6g}, 95% CI [{ci_max[0]:.6g}, {ci_max[1]:.6g}]."
    )
    for name, _ in series_defs:
        f4 = all_fits[f"{name}|n=4 required R"]
        f7 = all_fits[f"{name}|n=7 extended R"]
        print(
            f"{name}: among R^beta vs (log R)^kappa models, n=4 better={f4['better_model']} "
            f"(RMS ratio {f4['rms_ratio']:.4g}); n=7 better={f7['better_model']} "
            f"(RMS ratio {f7['rms_ratio']:.4g})."
        )
    print(
        f"Over R <= 1000, a (log R)^kappa-type growth and a small power R^beta cannot be separated "
        f"when beta*log(R) is comparable to c*log(log R) variation; at 95% the smallest beta the data "
        f"could exclude is not below the upper CI endpoint {upper_beta_exclude:.6g} "
        f"(for A(R), n=4 power-law beta)."
    )
    print(
        "Windowed L2 (mean-square) integrals are averages over bands and do not constrain "
        "pointwise suprema beyond the sampled range [10,2000] and bracket [R,2R]."
    )
    print(
        "Each fit uses only 4 or 7 data points; confidence intervals are correspondingly wide."
    )
    print(
        f"Mean-value check A/A_pred: max |A/A_pred - 1| over R>=50 is {max_dev:.6g} at R={max_dev_R}; "
        f"|A/A_pred - 1| at R=1000 is {dev_1000:.6g}."
    )
    print(
        "A 95% CI for beta that excludes 0 is expected for any quantity growing like a power of log R "
        "over a finite range; it is not evidence of power-law growth."
    )
    if beta_max > 0.5:
        print(
            f"The fitted beta for max S ({beta_max:.6g}) exceeds 1/2, the exponent of the proven "
            "convexity bound for |zeta|^2; a finite-range fit is therefore not an asymptotic exponent."
        )
    for name, _ in series_defs:
        f4 = all_fits[f"{name}|n=4 required R"]
        f7 = all_fits[f"{name}|n=7 extended R"]
        print(
            f"{name}: largest power-law exponent not excluded by this fit (upper 95% CI beta), "
            f"n=4: {f4['power']['ci95_hi']:.6g}; n=7: {f7['power']['ci95_hi']:.6g}."
        )

    wall = time.perf_counter() - t_start
    print()
    print(f"Wall-clock time: {wall:.2f} s ({n_procs} worker processes)")

    out_json = {
        "label": "EXPLORATORY PROBE — proves nothing",
        "wall_seconds": wall,
        "procs": n_procs,
        "grid": {"t0": T0, "t1": T1, "h_fine": H_FINE, "n_fine": int(len(t_fine))},
        "rows": rows,
        "fits": all_fits,
        "flags": FLAGS,
        "verdict": {
            "beta_A_n4": beta_A,
            "ci95_beta_A": list(ci_A),
            "beta_maxS_n4": beta_max,
            "ci95_beta_maxS": list(ci_max),
            "upper_beta_95_A": upper_beta_exclude,
            "meanvalue_max_abs_ratio_minus_1_ge50": max_dev,
            "meanvalue_at_R1000_abs_ratio_minus_1": dev_1000,
            "beta_upper_ci_by_series": {
                name: {
                    "n4": all_fits[f"{name}|n=4 required R"]["power"]["ci95_hi"],
                    "n7": all_fits[f"{name}|n=7 extended R"]["power"]["ci95_hi"],
                }
                for name, _ in series_defs
            },
        },
    }
    json_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results_fgap.json")
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(out_json, f, indent=2)


if __name__ == "__main__":
    main()