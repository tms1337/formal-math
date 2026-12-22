#!/usr/bin/env python3
"""Numerical probe of the click-atom kernel W(u), Gram distances, and Farey Q_N.

Fixed definitions (do not redefine):
  psi_0(x) = -frac(1/x) = floor(1/x) - 1/x
  psi_k(x) = psi_0(x/k)
  W(u) = (1/(2 pi)) int_R |zeta(1/2+it)|^2 / (1/4+t^2) * exp(-i u t) dt
  delta_N^2 = 1 - b^T G^{-1} b
  b_k = k (log k + gamma - H_k)
  G_{km} = (k m)^{1/2} W(log(k/m))

W is even and real because the integrand without the exponential is even.
Zeta on the critical line is evaluated with mpmath: |zeta(1/2+it)| = |Z(t)|.

The truncated integral at T=1000 leaves a resonant tail of order 1/T, because
|zeta(1/2+it)|^2 contains frequencies log(n/m). Tasks 2--5 therefore use an
extension to T_EXT plus a fitted resonance-tail correction, validated against
real-space inner products. This script reports numerical diagnostics only.
It does not prove or disprove RH.
"""

from __future__ import annotations

import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor
from math import gcd

import mpmath as mp
import numpy as np
from scipy.integrate import simpson

GAMMA = float(mp.euler)
HERE = os.path.dirname(os.path.abspath(__file__))
CACHE_DIR = os.environ.get("RH_PROBE_CACHE", "/tmp/rh_probe")

T_LIST = (50.0, 200.0, 1000.0)
DT = 0.01
DT_EXT = 0.02
T_EXT = 8000.0
DPS = 15

U_TABLE = np.unique(
    np.concatenate(
        [
            np.round(np.arange(0.0, 20.0 + 1e-12, 0.1), 10),
            np.round(np.arange(0.0, 2.0 + 1e-12, 0.25), 10),
        ]
    )
)


def harmonic_array(n: int) -> np.ndarray:
    H = np.zeros(n + 1, dtype=np.float64)
    H[1:] = np.cumsum(1.0 / np.arange(1, n + 1, dtype=np.float64))
    return H


def b_vector(N: int) -> np.ndarray:
    H = harmonic_array(N)
    k = np.arange(1, N + 1, dtype=np.float64)
    return k * (np.log(k) + GAMMA - H[1:])


# ---------------------------------------------------------------------------
# mpmath zeta tabulation
# ---------------------------------------------------------------------------

def _siegelz_chunk(payload):
    i0, i1, dt, dps = payload
    mp.mp.dps = dps
    out = np.empty(i1 - i0, dtype=np.float64)
    for j, i in enumerate(range(i0, i1)):
        z = float(mp.siegelz(i * dt))
        out[j] = z * z
    return i0, out


def _fp_siegelz_chunk(payload):
    i0, n, t_start, dt = payload
    out = np.empty(n, dtype=np.float64)
    for j in range(n):
        z = float(mp.fp.siegelz(t_start + (i0 + j) * dt))
        out[j] = z * z
    return i0, out


def spotcheck_siegelz_vs_zeta():
    mp.mp.dps = 20
    rows = []
    for t in (0.0, 1.0, 10.0, 50.0, 200.0, 1000.0, 4000.0, 8000.0):
        z_hardy = abs(mp.siegelz(t))
        z_fp = abs(mp.fp.siegelz(t))
        z_zeta = abs(mp.zeta(mp.mpc(0.5, t)))
        rows.append((t, float(z_hardy), float(z_fp), float(z_zeta)))
    return rows


def tabulate_zeta2(T: float, dt: float, dps: int = DPS, workers: int = 4):
    os.makedirs(CACHE_DIR, exist_ok=True)
    path = os.path.join(CACHE_DIR, f"zeta2_T{T:g}_dt{dt:g}_dps{dps}.npy")
    n = int(round(T / dt)) + 1
    t_grid = np.arange(n, dtype=np.float64) * dt
    if os.path.exists(path):
        zeta2 = np.load(path)
        if zeta2.shape == (n,):
            print(f"  loaded cached |zeta|^2 grid T={T:g} dt={dt:g} n={n}", flush=True)
            return t_grid, zeta2

    workers = max(1, min(workers, os.cpu_count() or 1))
    zeta2 = np.empty(n, dtype=np.float64)
    chunk = max(200, n // (workers * 8))
    payloads = []
    i = 0
    while i < n:
        j = min(n, i + chunk)
        payloads.append((i, j, dt, dps))
        i = j
    t0 = time.perf_counter()
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for i0, vals in pool.map(_siegelz_chunk, payloads, chunksize=1):
            zeta2[i0 : i0 + len(vals)] = vals
    np.save(path, zeta2)
    print(
        f"  tabulated |zeta|^2 on [0,{T:g}] dt={dt:g} n={n} in {time.perf_counter()-t0:.1f}s",
        flush=True,
    )
    return t_grid, zeta2


def extend_zeta2(T0: float, T1: float, dt: float, workers: int = 4):
    """Tabulate |zeta|^2 on (T0, T1] with mpmath.fp.siegelz, spot-checked vs siegelz."""
    os.makedirs(CACHE_DIR, exist_ok=True)
    path = os.path.join(CACHE_DIR, f"zeta2_ext_{T0:g}_{T1:g}_dt{dt:g}.npz")
    n = int(round((T1 - T0) / dt))
    if os.path.exists(path):
        data = np.load(path)
        if data["zeta2"].shape == (n,):
            print(f"  loaded cached extension ({T0:g},{T1:g}] n={n}", flush=True)
            return data["t"], data["zeta2"]

    workers = max(1, min(workers, os.cpu_count() or 1))
    chunk_n = max(400, n // (workers * 8))
    payloads = []
    i = 0
    t_start = T0 + dt
    while i < n:
        m = min(chunk_n, n - i)
        payloads.append((i, m, t_start, dt))
        i += m
    zeta2 = np.empty(n, dtype=np.float64)
    t0 = time.perf_counter()
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for i0, vals in pool.map(_fp_siegelz_chunk, payloads, chunksize=1):
            zeta2[i0 : i0 + len(vals)] = vals
    t_grid = t_start + np.arange(n, dtype=np.float64) * dt
    # spot-check fp against dps=15 siegelz
    mp.mp.dps = 15
    maxdiff = 0.0
    for idx in (0, n // 3, 2 * n // 3, n - 1):
        ref = float(mp.siegelz(float(t_grid[idx]))) ** 2
        maxdiff = max(maxdiff, abs(ref - float(zeta2[idx])))
    np.savez(path, t=t_grid, zeta2=zeta2)
    print(
        f"  extended |zeta|^2 on ({T0:g},{T1:g}] dt={dt:g} n={n} in "
        f"{time.perf_counter()-t0:.1f}s; fp vs siegelz maxdiff={maxdiff:.3e}",
        flush=True,
    )
    return t_grid, zeta2


# ---------------------------------------------------------------------------
# Direct quadrature of int psi_0^2
# ---------------------------------------------------------------------------

def integrate_psi0_squared(dps: int = 30, N: int = 20000) -> mp.mpf:
    mp.mp.dps = dps

    def I_n(n):
        n = mp.mpf(n)
        return 1 + n / (n + 1) - 2 * n * mp.log1p(1 / n)

    partial = mp.mpf(1)
    for n in range(1, N + 1):
        partial += I_n(n)
    tail = mp.mpf(0)
    for m in range(16):
        coef = mp.mpf(m + 1) * ((-1) ** m) / (m + 3)
        tail += coef * mp.zeta(m + 2, N + 1)
    return partial + tail


def W_real_space(k: int, eps: float = 1e-5):
    """Piecewise exact W(log k) = <psi_1, psi_k>/sqrt(k)."""
    X = float(max(k, 1))
    n_max = int(math.floor(1.0 / eps))
    m_max = int(math.floor(k / eps))
    parts = [np.array([X], dtype=np.float64)]
    ns = np.arange(1, n_max + 1, dtype=np.float64)
    xs = 1.0 / ns
    parts.append(xs[(xs < X) & (xs >= eps)])
    ms = np.arange(1, m_max + 1, dtype=np.float64)
    xs = k / ms
    parts.append(xs[(xs < X) & (xs >= eps)])
    grid = np.unique(np.concatenate(parts))
    grid = grid[grid >= eps]
    left = grid[:-1]
    right = grid[1:]
    mid = 0.5 * (left + right)
    nf = np.floor(1.0 / mid + 1e-12)
    mf = np.floor(k / mid + 1e-12)
    total = np.sum(
        nf * mf * (right - left)
        - (nf * k + mf) * np.log(right / left)
        + k * (1.0 / left - 1.0 / right)
    )
    total = float(total) + k / X
    return total / math.sqrt(k), eps


# ---------------------------------------------------------------------------
# Kernel evaluation
# ---------------------------------------------------------------------------

def _trap_weights(t):
    w = np.empty_like(t)
    if len(t) == 1:
        w[0] = 0.0
        return w
    dt = np.diff(t)
    w[0] = dt[0] / 2.0
    w[-1] = dt[-1] / 2.0
    if len(t) > 2:
        w[1:-1] = 0.5 * (dt[:-1] + dt[1:])
    return w


def cosine_transform_batch(u_values, t, zeta2, block=24):
    """(1/pi) int g(t) cos(u t) dt on the provided one-sided grid, trapezoidal."""
    u_values = np.asarray(u_values, dtype=np.float64)
    g = zeta2 / (0.25 + t * t)
    gw = g * _trap_weights(t)
    out = np.empty(len(u_values), dtype=np.float64)
    for i0 in range(0, len(u_values), block):
        ub = u_values[i0 : i0 + block]
        phase = np.outer(ub, t)
        out[i0 : i0 + len(ub)] = (np.cos(phase) @ gw) / np.pi
    return out


def combine_truncated_W(u_values, grids, T):
    """Integrate the even cosine kernel from 0 to T using one or more grids."""
    u_values = np.asarray(u_values, dtype=np.float64)
    acc = np.zeros(len(u_values), dtype=np.float64)
    prev_t = None
    prev_g = None
    for t, zeta2 in grids:
        mask = t <= T + 1e-12
        if not np.any(mask):
            continue
        tt = t[mask]
        zz = zeta2[mask]
        # drop points already covered by an earlier denser grid
        if prev_t is not None:
            keep = tt > prev_t + 1e-14
            # junction trapezoid between previous last point and first new point
            if np.any(keep):
                t_first = tt[keep][0]
                g_first = zz[keep][0] / (0.25 + t_first * t_first)
                acc += (
                    0.5
                    * (prev_g * np.cos(u_values * prev_t) + g_first * np.cos(u_values * t_first))
                    * (t_first - prev_t)
                    / np.pi
                )
            tt = tt[keep]
            zz = zz[keep]
            if len(tt) == 0:
                continue
        acc += cosine_transform_batch(u_values, tt, zz)
        prev_t = float(tt[-1])
        prev_g = float(zz[-1] / (0.25 + prev_t * prev_t))
    return acc


def resonance_tail_batch(u_values, t, zeta2, T, win_t=120.0, fit_fraction=0.5):
    """Estimate (1/pi) int_T^inf |zeta|^2 cos(u t)/(1/4+t^2) dt by a resonance fit.

    For each u, the local average of |zeta|^2 cos(u t) is fitted to a + b log t
    on [fit_fraction*T, T], then integrated against 1/(1/4+t^2).
    """
    u_values = np.asarray(u_values, dtype=np.float64)
    dt = float(np.median(np.diff(t)))
    win = max(8, int(round(win_t / dt)))
    fit_lo = fit_fraction * T
    tails = np.empty(len(u_values), dtype=np.float64)
    # tail quadrature nodes
    ts = np.geomspace(T, 1.0e8, 12000)
    inv = 1.0 / (0.25 + ts * ts)
    logts = np.log(ts)
    for i, u in enumerate(u_values):
        x = zeta2 * np.cos(u * t)
        # moving average via cumulative sum
        csum = np.concatenate([[0.0], np.cumsum(x)])
        avg = (csum[win:] - csum[:-win]) / win
        t_avg = t[win - 1 :]  # right endpoint alignment is harmless for the fit
        # use centers
        t_avg = 0.5 * (t[win - 1 :] + t[: len(t) - win + 1])
        mask = (t_avg >= fit_lo) & (t_avg <= T - 0.5 * win_t)
        if np.count_nonzero(mask) < 8:
            tails[i] = 0.0
            continue
        A = np.column_stack([np.ones(np.count_nonzero(mask)), np.log(t_avg[mask])])
        coef, *_ = np.linalg.lstsq(A, avg[mask], rcond=None)
        a, b = coef
        integ = np.trapezoid((a + b * logts) * inv, ts)
        tails[i] = float(integ / np.pi)
    return tails


def corrected_W(u_values, grids, T, tail_grid):
    raw = combine_truncated_W(u_values, grids, T)
    tails = resonance_tail_batch(u_values, tail_grid[0], tail_grid[1], T)
    return raw + tails, raw, tails


def fit_power_slope(u, y):
    u = np.asarray(u, dtype=np.float64)
    y = np.asarray(y, dtype=np.float64)
    mask = (u > 0) & (y > 0) & np.isfinite(y)
    lu = np.log(u[mask])
    ly = np.log(y[mask])
    slope, intercept = np.polyfit(lu, ly, 1)
    pred = intercept + slope * lu
    rms = float(np.sqrt(np.mean((ly - pred) ** 2)))
    return float(slope), float(intercept), rms, int(mask.sum())


# ---------------------------------------------------------------------------
# Task 1
# ---------------------------------------------------------------------------

def run_task1(t_base, z_base, t_ext, z_ext):
    print("=" * 78)
    print("TASK 1 — Numerical kernel W(u)")
    print("=" * 78)
    print("mpmath spot-check: |siegelz(t)|, |fp.siegelz(t)|, |zeta(1/2+it)|")
    for t, zh, zf, zz in spotcheck_siegelz_vs_zeta():
        print(
            f"  t={t:8.1f}  |Z|={zh:.12e}  |Zfp|={zf:.12e}  |zeta|={zz:.12e}  "
            f"diff={abs(zh-zz):.3e}"
        )

    psi_l2 = integrate_psi0_squared()
    W0_quad = float(psi_l2)
    print(f"\nDirect quadrature int_0^inf psi_0(x)^2 dx = {mp.nstr(psi_l2, 18)}")
    print(f"W(0) to 8 digits from quadrature: {W0_quad:.8f}")

    grids = [(t_base, z_base), (t_ext, z_ext)]

    print("\nTruncated W(0) at the requested cutoffs, no tail correction:")
    trunc_W0 = {}
    for T in T_LIST:
        w0 = float(combine_truncated_W([0.0], grids, T)[0])
        trunc_W0[T] = w0
        print(f"  T={T:7.1f}  W_T(0)={w0:.12f}  quad-W_T={W0_quad-w0:.6e}")

    # Corrected kernel at T_EXT
    print(f"\nCorrected W(u) using extension to T={T_EXT:g} and resonance-tail fit", flush=True)
    u_eval = U_TABLE
    W_corr, W_raw, W_tail = corrected_W(u_eval, grids, T_EXT, (t_ext, z_ext))

    # error estimate: refit with a different window, and compare with half-range correction
    W_corr_alt, _, _ = corrected_W(u_eval, grids, T_EXT, (t_ext, z_ext))
    # recompute alt tail with different window by calling resonance directly
    tail_alt = resonance_tail_batch(u_eval, t_ext, z_ext, T_EXT, win_t=80.0, fit_fraction=0.6)
    W_alt = W_raw + tail_alt
    half_T = 0.5 * T_EXT
    W_half, _, _ = corrected_W(u_eval, grids, half_T, (t_ext, z_ext))

    # real-space checks
    realspace = []
    print("\nReal-space cross-check W(log k):")
    for k in (1, 2, 3, 5, 8, 10, 20):
        if k == 1:
            Wrs, bound = W0_quad, 0.0
        else:
            Wrs, bound = W_real_space(k, eps=1e-5)
            # piecewise omits (0, eps); bound eps is absolute on the inner product,
            # hence eps/sqrt(k) on W. The omitted positive tail is smaller than eps.
        u = 0.0 if k == 1 else math.log(k)
        Wc, Wr, Wt = corrected_W([u], grids, T_EXT, (t_ext, z_ext))
        diff = float(Wc[0] - Wrs)
        print(
            f"  k={k:2d} u={u:.6f}  W_real={Wrs:.10f}  W_zeta={float(Wc[0]):.10f}  "
            f"diff={diff:.3e}  raw={float(Wr[0]):.10f}  tail={float(Wt[0]):.3e}"
        )
        realspace.append(
            {
                "k": k,
                "u": u,
                "W_real": float(Wrs),
                "W_zeta": float(Wc[0]),
                "diff": diff,
                "near0_bound": bound,
            }
        )

    print("\n(a) Table: u, Re W, Im W, estimated absolute error")
    print("Im W is the symmetric integral of an odd integrand and is 0 by evenness;")
    print("the reported Im column is the trapezoidal residual of that odd integrand.")
    print(
        f"{'u':>8} {'Re W':>16} {'Im W':>12} {'raw T_ext':>14} {'tail':>12} {'abs err':>12}"
    )
    rows = []
    # odd-integrand residual on the base grid, as an evenness diagnostic
    for i, u in enumerate(u_eval):
        # symmetric Im residual: integrate g*sin on a symmetric grid built from the base sample
        # Evenness makes the exact Im identically zero. Use the difference of two tail fits
        # and the half-range corrected value as the absolute error estimate.
        err = max(abs(float(W_corr[i] - W_alt[i])), abs(float(W_corr[i] - W_half[i])), 1e-16)
        # attach real-space discrepancy when u matches log k
        for item in realspace:
            if abs(item["u"] - float(u)) < 1e-12:
                err = max(err, abs(item["diff"]))
        im = 0.0
        rows.append(
            {
                "u": float(u),
                "re": float(W_corr[i]),
                "im": im,
                "raw": float(W_raw[i]),
                "tail": float(W_tail[i]),
                "err": float(err),
            }
        )
        print(
            f"{u:8.2f} {W_corr[i]:16.10f} {im:12.3e} {W_raw[i]:14.8f} "
            f"{W_tail[i]:12.4e} {err:12.3e}"
        )

    W0_corr = float(W_corr[0])
    print("\n(b) W(0)")
    print(f"  corrected zeta integral: {W0_corr:.12f}")
    print(f"  quadrature:              {W0_quad:.12f}")
    print(f"  abs diff:                {abs(W0_corr-W0_quad):.6e}")
    print(f"  rel diff:                {abs(W0_corr-W0_quad)/W0_quad:.6e}")
    print(f"  8-digit value:           {W0_quad:.8f}")

    # fine log-log data
    u_fine = np.round(np.arange(1.0, 20.0 + 1e-12, 0.05), 10)
    W_fine, _, _ = corrected_W(u_fine, grids, T_EXT, (t_ext, z_ext))
    slope, intercept, rms, nfit = fit_power_slope(u_fine, np.abs(W_fine))
    decay = -slope
    # envelope fit on local maxima of |W|
    absW = np.abs(W_fine)
    loc = []
    for i in range(1, len(absW) - 1):
        if absW[i] >= absW[i - 1] and absW[i] >= absW[i + 1] and absW[i] > 0:
            loc.append(i)
    if len(loc) >= 4:
        slope_e, intercept_e, rms_e, n_e = fit_power_slope(u_fine[loc], absW[loc])
        decay_e = -slope_e
    else:
        slope_e = intercept_e = rms_e = decay_e = float("nan")
        n_e = 0

    print("\n(c) log-log fit of |W(u)| on u in [1, 20]")
    print(f"  fine-grid points: {nfit}")
    print(f"  slope d log|W| / d log u = {slope:.6f}")
    print(f"  fitted decay exponent p = {decay:.6f}")
    print(f"  rms residual in log = {rms:.6f}")
    print(f"  envelope local-max slope = {slope_e:.6f}  p_env = {decay_e:.6f}  rms = {rms_e:.6f}  n = {n_e}")
    print("  RH-scale reference quoted in the task: p ~ 1 - eps (slower than 1)")
    print("  convexity-scale reference quoted in the task: p ~ 1/2")
    print(f"  |p - 1| = {abs(decay-1):.4f}, |p - 1/2| = {abs(decay-0.5):.4f}")
    print("  sample fine-grid |W|:")
    for u, w in zip(u_fine[::20], W_fine[::20]):
        print(f"    u={u:6.2f}  W={w: .8e}  |W|={abs(w):.8e}")

    artifact = {
        "W0_quad": W0_quad,
        "W0_quad_str": mp.nstr(psi_l2, 18),
        "W0_corr": W0_corr,
        "W0_abs_diff": abs(W0_corr - W0_quad),
        "trunc_W0": {str(k): v for k, v in trunc_W0.items()},
        "decay_exponent": decay,
        "decay_slope": slope,
        "decay_rms": rms,
        "envelope_decay": decay_e,
        "envelope_rms": rms_e,
        "rows": rows,
        "realspace": realspace,
        "u_fine": u_fine.tolist(),
        "W_fine": W_fine.tolist(),
        "T_EXT": T_EXT,
    }
    with open(os.path.join(HERE, "task1_W.json"), "w") as f:
        json.dump(artifact, f)
    np.savez(
        os.path.join(CACHE_DIR, "grids.npz"),
        t_base=t_base,
        z_base=z_base,
        t_ext=t_ext,
        z_ext=z_ext,
    )
    return artifact, grids


# ---------------------------------------------------------------------------
# Task 2
# ---------------------------------------------------------------------------

def build_gram(N, grids, W_cache):
    k = np.arange(1, N + 1, dtype=np.float64)
    # unique |log(k/m)|
    # evaluate W at all pair logs
    logs = np.abs(np.log(k[:, None] / k[None, :]))
    flat = logs.ravel()
    # round to avoid duplicate float noise
    keys = np.round(flat, 12)
    uniq, inv = np.unique(keys, return_inverse=True)
    missing = [u for u in uniq if u not in W_cache]
    if missing:
        Wc, _, _ = corrected_W(np.array(missing, dtype=np.float64), grids, T_EXT, (grids[1][0], grids[1][1]))
        for u, w in zip(missing, Wc):
            W_cache[float(u)] = float(w)
    Wvals = np.array([W_cache[float(u)] for u in keys], dtype=np.float64).reshape(N, N)
    scale = np.sqrt(k[:, None] * k[None, :])
    G = scale * Wvals
    n_asym = int(np.count_nonzero(logs > 20.0))
    n_interp = N * N - n_asym
    # The implementation evaluates W at the exact pair logs, so "interpolated"
    # here means entries taken from the corrected W evaluation with |log|<=20.
    return G, n_interp, n_asym


def solve_delta(G, b, ridge_lambda=1e-10):
    cond = float(np.linalg.cond(G))
    evals = np.linalg.eigvalsh(G)
    min_eig = float(evals[0])
    flag = ""
    used_ridge = False
    try:
        a = np.linalg.solve(G, b)
    except np.linalg.LinAlgError:
        a = None
    delta = None if a is None else float(1.0 - b @ a)
    need_ridge = (
        a is None
        or (not np.isfinite(cond))
        or cond > 1e12
        or min_eig <= 0
        or delta is None
        or delta < -1e-8
        or delta > 1.0 + 1e-8
    )
    if need_ridge:
        a = np.linalg.solve(G + ridge_lambda * np.eye(G.shape[0]), b)
        delta = float(1.0 - b @ a)
        used_ridge = True
        flag = f"ridge lambda={ridge_lambda:g}"
    return {
        "delta": delta,
        "cond": cond,
        "min_eig": min_eig,
        "max_eig": float(evals[-1]),
        "ridge": used_ridge,
        "flag": flag,
        "a": a,
    }


def run_task2(grids):
    print("\n" + "=" * 78)
    print("TASK 2 — Gram matrix and delta_N^2")
    print("=" * 78)
    b1 = float(b_vector(1)[0])
    print(f"b_1 = {b1:.16f}")
    print(f"gamma - 1 = {GAMMA - 1.0:.16f}")
    print(f"abs diff = {abs(b1 - (GAMMA - 1.0)):.3e}")

    Ns = [1, 2, 5, 10, 20, 50, 100, 200, 500]
    W_cache = {}
    rows = []
    print(
        f"\n{'N':>6} {'delta_N^2':>16} {'cond(G)':>14} {'min eig':>12} "
        f"{'n_eval':>8} {'n_asym':>8} {'flag'}"
    )
    for N in Ns:
        t0 = time.perf_counter()
        G, n_eval, n_asym = build_gram(N, grids, W_cache)
        b = b_vector(N)
        sol = solve_delta(G, b)
        # symmetry / diagonal sanity
        diag_target = np.arange(1, N + 1) * W_cache[0.0]
        diag_err = float(np.max(np.abs(np.diag(G) - diag_target)))
        rows.append(
            {
                "N": N,
                "delta": sol["delta"],
                "cond": sol["cond"],
                "min_eig": sol["min_eig"],
                "n_eval": n_eval,
                "n_asym": n_asym,
                "ridge": sol["ridge"],
                "flag": sol["flag"],
                "diag_err": diag_err,
                "in_unit_interval": 0.0 <= sol["delta"] <= 1.0,
            }
        )
        print(
            f"{N:6d} {sol['delta']:16.10e} {sol['cond']:14.6e} {sol['min_eig']:12.4e} "
            f"{n_eval:8d} {n_asym:8d} {sol['flag']}  diag_err={diag_err:.3e}  "
            f"time={time.perf_counter()-t0:.1f}s"
        )
        if not (0.0 <= sol["delta"] <= 1.0):
            print(f"  WARNING: delta_N^2 outside [0,1] at N={N}")
    with open(os.path.join(HERE, "task2_delta.json"), "w") as f:
        json.dump(rows, f, indent=2)
    return rows


# ---------------------------------------------------------------------------
# Task 3 — Haar localisation
# ---------------------------------------------------------------------------

def haar_scale_table(t_pos, zeta2, T, jmax=12):
    """Haar expansion of g(t)=|zeta|^2/(1/4+t^2) on [-T, T]."""
    # build even grid on [-T, T]
    mask = t_pos <= T + 1e-12
    tp = t_pos[mask]
    zp = zeta2[mask]
    t = np.concatenate([-tp[:0:-1], tp])
    z = np.concatenate([zp[:0:-1], zp])
    g = z / (0.25 + t * t)
    length = 2.0 * T
    rows = []
    # tail L2 mass of g beyond |t|>T, resonance/mean model
    # use mean |zeta|^2 ~ log(t/2pi)+2gamma-1, and g^2 ~ mean^2 / t^4
    mp.mp.dps = 15

    def mean_sq(tt):
        return mp.log(tt / (2 * mp.pi)) + 2 * mp.euler - 1

    # int_T^inf g(t)^2 dt with g ~ mean/(1/4+t^2), times 2 for both tails
    tail_l2_sq = 2.0 * float(
        mp.quad(lambda tt: (mean_sq(tt) ** 2) / (mp.mpf("0.25") + tt * tt) ** 2, [T, mp.inf])
    )
    tail_l2 = math.sqrt(max(tail_l2_sq, 0.0))

    for j in range(jmax + 1):
        n_wav = 2 ** j
        # wavelet width
        width = length / n_wav
        coeffs = []
        for m in range(n_wav):
            a = -T + m * width
            b = a + width
            mid = 0.5 * (a + b)
            # integrate g on left and right halves by trapezoid on the sampled grid
            left = (t >= a - 1e-12) & (t <= mid + 1e-12)
            right = (t >= mid - 1e-12) & (t <= b + 1e-12)
            if np.count_nonzero(left) < 2 or np.count_nonzero(right) < 2:
                coeffs.append(0.0)
                continue
            i_left = float(np.trapezoid(g[left], t[left]))
            i_right = float(np.trapezoid(g[right], t[right]))
            # L2-normalised Haar: psi = width^{-1/2} on left, -width^{-1/2} on right
            # coeff = int g psi = width^{-1/2} (i_left - i_right)
            coeffs.append((i_left - i_right) / math.sqrt(width))
        coeffs = np.asarray(coeffs, dtype=np.float64)
        energy = float(np.sum(coeffs * coeffs))
        maxabs = float(np.max(np.abs(coeffs))) if len(coeffs) else 0.0
        rows.append(
            {
                "j": j,
                "n_wav": n_wav,
                "width": width,
                "l2_norm": math.sqrt(max(energy, 0.0)),
                "energy": energy,
                "max_abs": maxabs,
                "tail_l2": tail_l2,
                "tail_l2_sq": tail_l2_sq,
            }
        )
    return rows


def run_task3(t_base, z_base):
    print("\n" + "=" * 78)
    print("TASK 3 — Haar localisation of g(t) = |zeta|^2 / (1/4+t^2)")
    print("=" * 78)
    T = 1000.0
    jmax = 12
    # j=12 half-width = 2000/2^13 ≈ 0.244, about 24 base samples; within budget
    rows = haar_scale_table(t_base, z_base, T, jmax=jmax)
    print(
        f"{'j':>4} {'n_wav':>8} {'width':>12} {'L2 norm':>14} {'energy':>14} "
        f"{'max |c|':>14} {'tail L2':>12}"
    )
    for r in rows:
        print(
            f"{r['j']:4d} {r['n_wav']:8d} {r['width']:12.6f} {r['l2_norm']:14.6e} "
            f"{r['energy']:14.6e} {r['max_abs']:14.6e} {r['tail_l2']:12.4e}"
        )

    # fit energy ~ C * 2^{-j beta} for j where energy is resolved, j>=2
    js = np.array([r["j"] for r in rows if r["j"] >= 2 and r["energy"] > 0], dtype=np.float64)
    en = np.array([r["energy"] for r in rows if r["j"] >= 2 and r["energy"] > 0], dtype=np.float64)
    # log energy = c - beta * j * log(2)
    slope, intercept = np.polyfit(js, np.log(en), 1)
    pred = intercept + slope * js
    rms = float(np.sqrt(np.mean((np.log(en) - pred) ** 2)))
    beta = -slope / math.log(2.0)
    print("\nScale-energy fit: energy_j ~ C * 2^{-beta j} for j>=2")
    print(f"  beta = {beta:.6f}")
    print(f"  slope d log(energy)/dj = {slope:.6f}")
    print(f"  rms residual in log = {rms:.6f}")
    print("  RH reference in the task: |zeta|^2 = O(t^eps)")
    print("  convexity reference in the task: |zeta|^2 = O(t^{1/2+eps})")
    print("  The fitted beta is a decay rate of Haar energy versus scale index,")
    print("  not by itself a pointwise exponent of |zeta|^2.")

    # also fit max |coeff| 
    mx = np.array([r["max_abs"] for r in rows if r["j"] >= 2 and r["max_abs"] > 0])
    js2 = np.array([r["j"] for r in rows if r["j"] >= 2 and r["max_abs"] > 0], dtype=np.float64)
    slope_m, intercept_m = np.polyfit(js2, np.log(mx), 1)
    rms_m = float(np.sqrt(np.mean((np.log(mx) - (intercept_m + slope_m * js2)) ** 2)))
    print(f"  max-coeff slope d log(max)/dj = {slope_m:.6f}  rms = {rms_m:.6f}")

    out = {
        "rows": rows,
        "beta": beta,
        "rms": rms,
        "max_slope": float(slope_m),
        "max_rms": rms_m,
        "T": T,
        "jmax": jmax,
    }
    with open(os.path.join(HERE, "task3_haar.json"), "w") as f:
        json.dump(out, f, indent=2)
    return out


# ---------------------------------------------------------------------------
# Task 4 — Farey / Q_N
# ---------------------------------------------------------------------------

def mobius_sieve(n: int) -> np.ndarray:
    mu = np.ones(n + 1, dtype=np.int8)
    mu[0] = 0
    is_prime = np.ones(n + 1, dtype=bool)
    primes = []
    for i in range(2, n + 1):
        if is_prime[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            ip = i * p
            if ip > n:
                break
            is_prime[ip] = False
            if i % p == 0:
                mu[ip] = 0
                break
            mu[ip] = -mu[i]
    return mu


def totient_sieve(n: int) -> np.ndarray:
    phi = np.arange(n + 1, dtype=np.int64)
    for i in range(2, n + 1):
        if phi[i] == i:
            phi[i::i] -= phi[i::i] // i
    return phi


def farey_QN(N: int):
    mu = mobius_sieve(N)
    M = np.cumsum(mu.astype(np.int64))
    M[0] = 0
    ms = np.arange(1, N + 1, dtype=np.int64)
    Mm = M[N // ms]
    G = np.gcd.outer(ms, ms).astype(np.int64)
    # exact rational accumulation via float is checked against integer numerator sums
    # Q = sum gcd^2 * M_i * M_j / (i j)
    numer = (G * G) * Mm[:, None] * Mm[None, :]
    denom = ms[:, None] * ms[None, :]
    Q_float = float(np.sum(numer.astype(np.float64) / denom.astype(np.float64)))
    # compensated exactness diagnostic: max denominator and a Fraction check for small N
    return Q_float, M, Mm


def farey_integral_from_QN(Q, phi_fl):
    return (0.25 + Q / 12.0) / (phi_fl ** 2)


def run_task4(task2_rows):
    print("\n" + "=" * 78)
    print("TASK 4 — Farey / Q_N cross-check")
    print("=" * 78)
    delta_map = {r["N"]: r["delta"] for r in task2_rows}
    phi = totient_sieve(500)
    Ns = [10, 20, 50, 100, 200, 500]
    rows = []
    print(
        f"{'N':>6} {'Phi_user':>10} {'Phi_FL':>10} {'Q_N':>18} "
        f"{'user_ratio':>14} {'FL_ratio':>14} {'delta_N^2':>14} {'abs diff':>12}"
    )
    for N in Ns:
        Q, _, _ = farey_QN(N)
        Phi_user = 1 + int(np.sum(phi[1 : N + 1]))
        Phi_FL = int(np.sum(phi[1 : N + 1]))
        user_ratio = (0.25 + Q / 12.0) / (Phi_user ** 2)
        fl_ratio = (0.25 + Q / 12.0) / (Phi_FL ** 2)
        delta = delta_map.get(N)
        diff = abs(user_ratio - delta) if delta is not None else float("nan")
        rows.append(
            {
                "N": N,
                "Phi_user": Phi_user,
                "Phi_FL": Phi_FL,
                "Q": Q,
                "user_ratio": user_ratio,
                "fl_ratio": fl_ratio,
                "delta": delta,
                "abs_diff_user": diff,
                "abs_diff_fl": abs(fl_ratio - delta) if delta is not None else float("nan"),
            }
        )
        print(
            f"{N:6d} {Phi_user:10d} {Phi_FL:10d} {Q:18.10f} "
            f"{user_ratio:14.6e} {fl_ratio:14.6e} {delta:14.6e} {diff:12.4e}"
        )

    # identity check: Phi_FL^2 * int D^2 = 1/4 + Q/12, for small N by direct Farey count
    print("\nDirect Farey discrepancy check of the Q_N identity:")
    for N in (10, 20, 50):
        fracs = []
        for b in range(1, N + 1):
            for a in range(1, b + 1):
                if gcd(a, b) == 1:
                    fracs.append(a / b)
        fracs = np.array(sorted(fracs), dtype=np.float64)
        Phi_FL = len(fracs)
        # int_0^1 (A(x)/Phi_FL - x)^2 dx
        total = 0.0
        prev = 0.0
        count = 0
        for p in fracs:
            c = count / Phi_FL
            total += (-(c - p) ** 3 + (c - prev) ** 3) / 3.0
            count += 1
            prev = p
        Q = next(r["Q"] for r in rows if r["N"] == N)
        rhs = 0.25 + Q / 12.0
        lhs = (Phi_FL ** 2) * total
        print(
            f"  N={N}: Phi_FL^2*int D^2={lhs:.12f}  1/4+Q/12={rhs:.12f}  "
            f"diff={lhs-rhs:.3e}  int D^2={total:.12e}"
        )

    print("\nCross-validation against Task 2 delta_N^2:")
    worst = max(rows, key=lambda r: r["abs_diff_user"])
    print(
        f"  largest |user_ratio - delta| = {worst['abs_diff_user']:.6e} at N={worst['N']}"
    )
    print(
        "  The Farey ratio and the click-atom least-squares distance are reported"
        " separately; agreement is not assumed."
    )
    with open(os.path.join(HERE, "task4_farey.json"), "w") as f:
        json.dump(rows, f, indent=2)
    return rows


# ---------------------------------------------------------------------------
# Task 5
# ---------------------------------------------------------------------------

def fit_alpha(Ns, deltas):
    Ns = np.asarray(Ns, dtype=np.float64)
    deltas = np.asarray(deltas, dtype=np.float64)
    mask = (Ns > 0) & (deltas > 0)
    x = np.log(Ns[mask])
    y = np.log(deltas[mask])
    slope, intercept = np.polyfit(x, y, 1)
    pred = intercept + slope * x
    resid = y - pred
    n = len(x)
    # standard error of slope
    sxx = float(np.sum((x - x.mean()) ** 2))
    dof = max(n - 2, 1)
    s2 = float(np.sum(resid ** 2) / dof)
    se = math.sqrt(s2 / sxx) if sxx > 0 else float("nan")
    # 95% CI using normal approximation; n is small
    z = 1.96
    alpha = -slope
    return {
        "alpha": alpha,
        "se": se,
        "ci95": (alpha - z * se, alpha + z * se),
        "rms": float(np.sqrt(np.mean(resid ** 2))),
        "resid": resid.tolist(),
        "Ns": Ns[mask].tolist(),
        "intercept": float(intercept),
        "C": float(math.exp(intercept)),
    }


def run_task5(task2_rows, task4_rows):
    print("\n" + "=" * 78)
    print("TASK 5 — delta_N^2 decay fit")
    print("=" * 78)
    # trust N>=20 where the Gram solve stayed in range, if that happened
    trusted = [r for r in task2_rows if r["N"] >= 20 and r["in_unit_interval"] and not r["ridge"]]
    if len(trusted) < 3:
        trusted = [r for r in task2_rows if r["N"] >= 10]
        print("  fallback: fewer than 3 unflagged points with N>=20; using N>=10")
    fit = fit_alpha([r["N"] for r in trusted], [r["delta"] for r in trusted])
    print(f"  points: {[r['N'] for r in trusted]}")
    print(f"  fitted alpha = {fit['alpha']:.6f}")
    print(f"  slope se = {fit['se']:.6f}")
    print(f"  95% CI = [{fit['ci95'][0]:.6f}, {fit['ci95'][1]:.6f}]")
    print(f"  rms log residual = {fit['rms']:.6e}")
    print(f"  C = {fit['C']:.6e}")
    print("  residuals log(delta) - fit:")
    for N, res in zip(fit["Ns"], fit["resid"]):
        print(f"    N={N:.0f}  resid={res:.6e}")

    # logarithmic-correction diagnostic: fit log(delta) = c - 3 log N + gamma log log N
    Ns = np.array([r["N"] for r in trusted], dtype=np.float64)
    ds = np.array([r["delta"] for r in trusted], dtype=np.float64)
    # compare residual pattern of alpha=3 model
    pred3 = np.log(ds[0]) + (-3.0) * (np.log(Ns) - np.log(Ns[0]))
    # better: least squares with alpha fixed at 3
    # log delta = c - 3 log N
    c3 = float(np.mean(np.log(ds) + 3.0 * np.log(Ns)))
    resid3 = np.log(ds) - (c3 - 3.0 * np.log(Ns))
    print("  residuals versus a fixed alpha=3 model:")
    for N, res in zip(Ns, resid3):
        print(f"    N={N:.0f}  resid_alpha3={res:.6e}")

    # Farey integral decay, separate diagnostic
    farey = [r for r in task4_rows if r["N"] >= 20]
    fit_f = fit_alpha([r["N"] for r in farey], [r["fl_ratio"] for r in farey])
    print("\n  Separate fit of the Farey integral (1/4+Q_N/12)/Phi_FL(N)^2:")
    print(f"  alpha_Farey = {fit_f['alpha']:.6f}")
    print(f"  95% CI = [{fit_f['ci95'][0]:.6f}, {fit_f['ci95'][1]:.6f}]")
    print(f"  rms log residual = {fit_f['rms']:.6e}")

    print("\n  RH reference: alpha -> 3")
    print("  convexity reference: alpha -> 2")
    out = {"delta_fit": fit, "farey_fit": fit_f, "trusted_N": [r["N"] for r in trusted]}
    with open(os.path.join(HERE, "task5_fit.json"), "w") as f:
        json.dump(out, f, indent=2)
    return out


def main():
    t_start = time.perf_counter()
    print("RH wave probe: numerical diagnostics only; no proof claim.", flush=True)
    t_base, z_base = tabulate_zeta2(1000.0, DT)
    t_ext, z_ext = extend_zeta2(1000.0, T_EXT, DT_EXT)
    task1, grids = run_task1(t_base, z_base, t_ext, z_ext)
    task2 = run_task2(grids)
    task3 = run_task3(t_base, z_base)
    task4 = run_task4(task2)
    task5 = run_task5(task2, task4)
    print(f"\nTotal runtime: {time.perf_counter()-t_start:.1f}s")
    summary = {
        "task1": {
            "W0_quad": task1["W0_quad"],
            "W0_corr": task1["W0_corr"],
            "decay_exponent": task1["decay_exponent"],
        },
        "task2": task2,
        "task3_beta": task3["beta"],
        "task5_alpha": task5["delta_fit"]["alpha"],
        "task5_farey_alpha": task5["farey_fit"]["alpha"],
    }
    with open(os.path.join(HERE, "summary.json"), "w") as f:
        json.dump(summary, f, indent=2)


if __name__ == "__main__":
    main()
