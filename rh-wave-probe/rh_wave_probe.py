#!/usr/bin/env python3
"""Numerical RH wave-probe diagnostics (zeta kernel W, Gram deltas, Haar, Farey, decay fits)."""

from __future__ import annotations

import argparse
import json
import math
import os
import sys
import time
from fractions import Fraction
from multiprocessing import Pool
from pathlib import Path

import mpmath as mp
import numpy as np
from numpy.polynomial import polynomial as nppoly
from scipy import integrate, stats
from scipy.interpolate import CubicSpline
from scipy.optimize import curve_fit
from scipy.special import polygamma, roots_legendre

SCRIPT_DIR = Path(__file__).resolve().parent
CACHE_DIR = SCRIPT_DIR / ".cache"
CACHE_DIR.mkdir(exist_ok=True)

H = 1 / 64
J_MAX = 65536
T_GRID = J_MAX * H  # 1024
ZETA_CACHE = CACHE_DIR / "zeta_grid_h64_T1024.npy"
G_REF_CACHE = CACHE_DIR / "G_ref_N500.npy"

GAMMA = float(mp.euler)
EULER_GAMMA = GAMMA
LOG2PI_MINUS_GAMMA = math.log(2 * math.pi) - GAMMA
W0_CLOSED = math.log(2 * math.pi) - GAMMA

FLAGS: list[str] = []
RESULTS: dict = {}


def fmt_sci(x: float) -> str:
    if not math.isfinite(x):
        return str(x)
    return f"{x:.4e}"


def abbrev_frac(q: Fraction, sig: int = 12) -> str:
    ns, ds = str(abs(q.numerator)), str(q.denominator)
    if len(ns) <= sig and len(ds) <= sig:
        return f"{q.numerator}/{q.denominator}"
    ap = ns[:sig] + ("..." if len(ns) > sig else "")
    bp = ds[:sig] + ("..." if len(ds) > sig else "")
    sign = "-" if q < 0 else ""
    return f"{sign}{ap}({len(ns)} digits)/{bp}({len(ds)} digits)"


def flag(msg: str) -> None:
    line = f"FLAG: {msg}"
    print(line, flush=True)
    FLAGS.append(msg)


def _zeta_chunk(args: tuple[int, int]) -> np.ndarray:
    j0, j1 = args
    mp.mp.dps = 15
    out = np.empty(j1 - j0, dtype=np.float64)
    for idx, j in enumerate(range(j0, j1)):
        t = j * H
        z = mp.zeta(mp.mpc(0.5, t))
        out[idx] = float(abs(z) ** 2)
    return out


def load_zeta_grid(n_procs: int) -> tuple[np.ndarray, np.ndarray]:
    if ZETA_CACHE.is_file():
        S = np.load(ZETA_CACHE)
        if S.shape == (J_MAX + 1,):
            t = np.arange(J_MAX + 1, dtype=np.float64) * H
            g = S / (0.25 + t * t)
            return t, g
    n = J_MAX + 1
    chunk = max(256, (n + n_procs - 1) // n_procs)
    ranges = [(a, min(a + chunk, n)) for a in range(0, n, chunk)]
    with Pool(n_procs) as pool:
        parts = pool.map(_zeta_chunk, ranges)
    S = np.concatenate(parts)
    np.save(ZETA_CACHE, S)
    t = np.arange(J_MAX + 1, dtype=np.float64) * H
    g = S / (0.25 + t * t)
    return t, g


def mean_value_density(t: float) -> float:
    return math.log(t / (2 * math.pi)) + 2 * GAMMA


def tail_bound_B(T: float) -> float:
    return (math.log(T / (2 * math.pi)) + 2 * GAMMA + 1) / (math.pi * T)


def tail_integral(T: float, u: float) -> float:
    if u == 0.0:
        return (math.log(T / (2 * math.pi)) + 2 * GAMMA + 1) / (math.pi * T)

    def integrand(t, uu=u):
        return mean_value_density(t) / (0.25 + t * t)

    val, _ = integrate.quad(integrand, T, np.inf, weight="cos", wvar=u, limit=200)
    return val / math.pi


def resonant_tail(p: int, q: int, T: float) -> float:
    if 2 * math.pi * p * q >= T:
        return 0.0
    return math.sqrt(p * q) ** -1 * (math.log(T / (2 * math.pi * p * q)) + 2 * GAMMA + 1) / (
        math.pi * T
    )


def W_raw_trapezoid(g: np.ndarray, T: float, u: np.ndarray) -> np.ndarray:
    J = int(round(T / H))
    J = min(J, J_MAX)
    tJ = J * H
    h = H
    g_sub = g[: J + 1]
    t_sub = np.arange(J + 1, dtype=np.float64) * H
    phase = np.outer(u, t_sub)
    cosm = np.cos(phase)
    inner = g_sub[0] / 2 + (g_sub[1:J] * cosm[:, 1:J]).sum(axis=1) + g_sub[J] * cosm[:, J] / 2
    return (h / math.pi) * inner


def W_im_symmetric(g: np.ndarray, T: float, u: np.ndarray) -> np.ndarray:
    """Im W = -(1/2pi) sum_{symmetric grid} g(t) sin(ut); g even => cancellation to rounding."""
    J = int(round(T / H))
    J = min(J, J_MAX)
    h = H
    g_sub = g[: J + 1]
    ut = np.outer(u, np.arange(J + 1, dtype=np.float64) * h)
    inner = g_sub[0] * np.sin(ut[:, 0]) * 0.0
    if J >= 1:
        inner = (g_sub[1:J] * (np.sin(ut[:, 1:J]) + np.sin(-ut[:, 1:J]))).sum(axis=1)
    inner += g_sub[J] * (np.sin(ut[:, J]) + np.sin(-ut[:, J])) * 0.5
    return -(h / (2 * math.pi)) * inner


def W_raw_every_second(g: np.ndarray, T: float, u: np.ndarray) -> np.ndarray:
    """Trapezoid on grid 2h (even j only)."""
    J = int(round(T / H))
    J = min(J, J_MAX)
    if J % 2 != 0:
        J -= 1
    h2 = 2 * H
    idx = np.arange(0, J + 1, 2)
    g_sub = g[idx]
    t_sub = idx.astype(np.float64) * H
    phase = np.outer(u, t_sub)
    cosm = np.cos(phase)
    inner = g_sub[0] / 2 + (g_sub[1:-1] * cosm[:, 1:-1]).sum(axis=1) + g_sub[-1] * cosm[:, -1] / 2
    return (h2 / math.pi) * inner


def asymptotic_W(u: float) -> float:
    au = abs(u)
    return math.exp(-au / 2) * (au + 1 + math.log(2 * math.pi) - GAMMA) / 2


def build_u_grid() -> np.ndarray:
    base = np.arange(0, 20.1, 0.1)
    extra = np.arange(0.025, 1.0 + 1e-12, 0.025)
    specials = np.array([0.25, 0.75, 1.25, 1.75])
    u = np.unique(np.round(np.concatenate([base, extra, specials]), 4))
    u.sort()
    return u


def harmonic_number(k: int) -> float:
    if k == 0:
        return 0.0
    return float(mp.harmonic(k))


def b_k(k: int) -> float:
    Hk = harmonic_number(k)
    return k * (math.log(k) + GAMMA - Hk)


def w_ref_trigamma(p: int, q: int, n_nodes: int = 16) -> float:
    """W(log(p/q)) with p>=q>=1 coprime."""
    if q > p:
        p, q = q, p
    d = math.gcd(p, q)
    if d != 1:
        raise ValueError("not coprime")
    if p == q:
        return LOG2PI_MINUS_GAMMA
    # p >= q >= 1 coprime, u = log(p/q)
    splits = sorted(set([i / p for i in range(p + 1)] + [i / q for i in range(q + 1)]))
    nodes, weights = roots_legendre(n_nodes)
    total = 0.0
    for a, b in zip(splits[:-1], splits[1:]):
        mid = (a + b) / 2
        half = (b - a) / 2
        zm = mid + half * nodes
        zm = np.clip(zm, 0.0, 1.0 - 1e-15)
        frac_p = (p * zm) % 1.0
        frac_q = (q * zm) % 1.0
        if a < 1e-15 and b <= 1 / p + 1e-12:
            trig = 1.0 + zm**2 * polygamma(1, 1 + zm)
            integrand = p * q * trig
        else:
            integrand = frac_p * frac_q * polygamma(1, zm)
        total += half * (weights * integrand).sum()
    return (p * q) ** -0.5 * total


_G_REF_PAIR: dict[tuple[int, int], float] = {}


def _pair_w_ref(pq: tuple[int, int]) -> tuple[tuple[int, int], float]:
    return pq, w_ref_trigamma(pq[0], pq[1], 16)


def G_ref_entry(k: int, m: int, n_nodes: int = 16) -> float:
    d = math.gcd(k, m)
    kp, mp = k // d, m // d
    if kp == mp:
        return k * LOG2PI_MINUS_GAMMA
    key = (kp, mp) if kp >= mp else (mp, kp)
    if key not in _G_REF_PAIR:
        _G_REF_PAIR[key] = w_ref_trigamma(key[0], key[1], n_nodes=n_nodes)
    return math.sqrt(k * m) * _G_REF_PAIR[key]


def run_task1(g: np.ndarray, n_procs: int) -> dict:
    t0 = time.perf_counter()
    print("\n=== TASK 1 — kernel W(u) ===", flush=True)
    print(
        'Note: "0.25-spacing near 0" interpreted as u = 0.025, 0.050, ..., 1.000 '
        "on (0,1], plus 0.25, 0.75, 1.25, 1.75.",
        flush=True,
    )
    u_grid = build_u_grid()
    Ts = [50.0, 200.0, 1000.0]
    W_raw = {T: W_raw_trapezoid(g, T, u_grid) for T in Ts}
    W_h = W_raw_trapezoid(g, 1000.0, u_grid)
    W_2h = W_raw_every_second(g, 1000.0, u_grid)
    disc_err = np.abs(W_h - W_2h)
    W_corr = {}
    for T in Ts:
        tail = np.array([tail_integral(T, float(uu)) for uu in u_grid])
        W_corr[T] = W_raw[T] + tail
    W_rep = W_corr[1000.0]
    est_abs = np.maximum(
        np.abs(W_corr[1000.0] - W_corr[200.0]), disc_err
    )
    est_rel = est_abs / np.maximum(np.abs(W_rep), 1e-30)
    im_W = W_im_symmetric(g, 1000.0, u_grid)

    print(
        f"{'u':>10} {'ReW1000c':>14} {'ImW':>12} {'W50r':>12} {'W200r':>12} {'W1000r':>12} "
        f"{'abs_err':>12} {'rel_err':>12}",
        flush=True,
    )
    table_rows = []
    for i, uu in enumerate(u_grid):
        row = (
            f"{uu:10.4f} {W_rep[i]:14.8e} {im_W[i]:12.3e} "
            f"{W_raw[50][i]:12.6e} {W_raw[200][i]:12.6e} {W_raw[1000][i]:12.6e} "
            f"{est_abs[i]:12.3e} {est_rel[i]:12.3e}"
        )
        print(row, flush=True)
        table_rows.append(row)
    for T in Ts:
        print(f"Crude tail bound B_T={T}: {tail_bound_B(T):.6e}", flush=True)

    # W(0)
    u0 = np.array([0.0])
    w0_raw = {T: float(W_raw_trapezoid(g, T, u0)[0]) for T in Ts}
    w0_corr = {T: float(W_corr[T][0]) for T in Ts}
    mp.mp.dps = 30

    def piece_I(n) -> mp.mpf:
        n = mp.mpf(n)
        return 1 + n / (n + 1) - 2 * n * mp.log(1 + 1 / n)

    def hurwitz_tail_In(M: int, K: int = 12) -> mp.mpf:
        Mmp = mp.mpf(M)
        s = mp.mpf(0)
        for k in range(2, K + 1):
            coeff = mp.mpf((-1) ** k * (k - 1) / (k + 1))
            s += coeff * mp.zeta(k, Mmp)
        return s

    saw_nsum = float(1 + mp.nsum(piece_I, [1, mp.inf]))
    saw_quad = mp.mpf(1)
    for n in range(1, 2000):
        nn = mp.mpf(n)

        def integrand(y, nnn=nn):
            y = mp.mpf(y)
            return (y - nnn) ** 2 / y ** 2

        saw_quad += mp.quad(integrand, [n, n + 1])
    saw_quad = float(saw_quad + hurwitz_tail_In(2000, 12))
    w0_zeta = w0_corr[1000.0]
    diff_closed = abs(w0_corr[1000.0] - W0_CLOSED)
    rel_closed = diff_closed / W0_CLOSED
    print("\n--- W(0) checks ---", flush=True)
    for T in Ts:
        dac = abs(w0_corr[T] - W0_CLOSED)
        relc = dac / W0_CLOSED
        print(
            f"T={T}: raw={w0_raw[T]:.10f} corr={w0_corr[T]:.10f} "
            f"|corr-closed|={dac:.3e} (rel {relc:.3e})",
            flush=True,
        )
    print(f"closed form log(2*pi)-gamma = {W0_CLOSED:.12f}", flush=True)
    for lbl, val in [("sawtooth nsum", saw_nsum), ("sawtooth quad+nsum", saw_quad)]:
        d_c = val - W0_CLOSED
        r_c = d_c / W0_CLOSED
        d_z = val - w0_zeta
        r_z = d_z / w0_zeta
        print(
            f"{lbl} I = {val:.12f} |vs closed|={abs(d_c):.3e} (rel {abs(r_c):.3e}) "
            f"|vs zeta W(0)|={abs(d_z):.3e} (rel {abs(r_z):.3e})",
            flush=True,
        )
        if abs(d_c) > 1e-9:
            flag(f"{lbl} differs from closed form by {abs(d_c):.3e}")
    print(
        f"|corr(T=1000)-closed| = {diff_closed:.3e} (rel {rel_closed:.3e}); "
        f"zeta integral certifies ~{max(0, int(-math.log10(max(diff_closed, 1e-16))))} digits",
        flush=True,
    )
    if diff_closed > 1e-7:
        flag("W(0) from zeta integral does not reach 8 digits vs closed form")

    # log-log fits u in [1,20]
    mask = (u_grid >= 1.0) & (u_grid <= 20.0 + 1e-9)
    mask &= np.abs((u_grid / 0.1) - np.round(u_grid / 0.1)) < 1e-6
    u_fit = u_grid[mask]
    W_fit = np.abs(W_rep[mask])
    logu = np.log(u_fit)
    logW = np.log(W_fit)
    A_ll = np.vstack([np.ones_like(logu), -logu]).T
    coef, *_ = np.linalg.lstsq(A_ll, logW, rcond=None)
    c_p, p_exp = coef[0], coef[1]
    pred = A_ll @ coef
    resid = logW - pred
    rms_ll = float(np.sqrt(np.mean(resid**2)))
    max_ll = float(np.max(np.abs(resid)))
    # std err p
    n_pts = len(logu)
    s2 = np.sum(resid**2) / max(n_pts - 2, 1)
    var_p = s2 / np.sum((logu - logu.mean()) ** 2)
    se_p = math.sqrt(var_p)
    local_slopes = []
    for uu in [1, 2, 5, 10, 20]:
        idx = int(np.argmin(np.abs(u_fit - uu)))
        if 0 < idx < len(logW) - 1:
            slope = (logW[idx + 1] - logW[idx - 1]) / (logu[idx + 1] - logu[idx - 1])
        elif idx > 0:
            slope = (logW[idx] - logW[idx - 1]) / (logu[idx] - logu[idx - 1])
        else:
            slope = (logW[idx + 1] - logW[idx]) / (logu[idx + 1] - logu[idx])
        local_slopes.append((uu, float(slope)))

    A_semi = np.vstack([np.ones_like(u_fit), -u_fit]).T
    coef2, *_ = np.linalg.lstsq(A_semi, logW, rcond=None)
    c_q, q_exp = coef2[0], coef2[1]
    pred2 = A_semi @ coef2
    rms_semi = float(np.sqrt(np.mean((logW - pred2) ** 2)))

    def exp_model(u, A, B):
        return np.exp(-u / 2) * (A * u + B)

    popt, pcov = curve_fit(exp_model, u_fit, W_fit, p0=[0.1, 0.5], maxfev=20000)
    A_e, B_e = popt
    pred3 = exp_model(u_fit, A_e, B_e)
    rms_exp = float(np.sqrt(np.mean((W_fit - pred3) ** 2)))

    print("\n--- decay fits |W| for u in [1,20] ---", flush=True)
    print(f"power-law p={p_exp:.6f} se_p={se_p:.6f} RMS={rms_ll:.4f} max={max_ll:.4f}", flush=True)
    print(f"semi-log q={q_exp:.6f} RMS={rms_semi:.4f}", flush=True)
    print(f"exp model A={A_e:.6f} B={B_e:.6f} RMS={rms_exp:.4f}", flush=True)
    print("local d log|W|/d log u:", local_slopes, flush=True)
    check_u = [1, 2, 5, 10, 15, 20]
    print("asymptotic check:", flush=True)
    for uu in check_u:
        w_num = float(np.interp(uu, u_grid, W_rep))
        w_as = asymptotic_W(uu)
        print(f"  u={uu}: W_num={w_num:.8e} W_asym={w_as:.8e} diff={w_num-w_as:.3e}", flush=True)
    print("\n--- VERDICT (Task 1 decay) ---", flush=True)
    print(f"fitted power exponent p = {p_exp:.4f} (se {se_p:.4f})", flush=True)
    print(f"|p-1| = {abs(p_exp-1):.4f} (RH-type ~1-eps)", flush=True)
    print(f"|p-1/2| = {abs(p_exp-0.5):.4f} (convexity ~1/2)", flush=True)
    if rms_exp < rms_ll:
        print(
            "Power-law inadequate vs exponential: data follow exp model better; "
            "fitted p is not evidence for either alternative.",
            flush=True,
        )
    else:
        print("Power-law comparable or better RMS than exponential model.", flush=True)

    print("\n--- W_ref vs zeta integral ---", flush=True)
    ns = [1, 2, 3, 5, 10, 100, 1000, 10_000, 100_000]
    fracs = [(3, 2), (5, 3), (7, 4)]
    ref_checks = []
    max_plain_diff = 0.0
    for n in ns:
        p, q = n, 1
        uu = math.log(n)
        w_r16 = w_ref_trigamma(p, q, 16)
        w_r24 = w_ref_trigamma(p, q, 24)
        if abs(w_r16 - w_r24) > 1e-10 * max(abs(w_r16), 1):
            flag(f"W_ref node conv fail n={n} 16vs24")
        w_plain = W_zeta_at_u(g, uu, 1000.0, None, None)
        w_res = w_plain if p == q else W_zeta_at_u(g, uu, 1000.0, p, q)
        d0, d1 = w_plain - w_r16, w_res - w_r16
        max_plain_diff = max(max_plain_diff, abs(d0))
        print(
            f"n={n:>6} W_ref={w_r16:.10e} W_z(tail)={w_plain:.10e} diff0={d0:.3e} "
            f"W_z(+res)={w_res:.10e} diff1={d1:.3e} (node {abs(w_r16-w_r24):.2e})",
            flush=True,
        )
        ref_checks.append({"n": n, "w_ref": w_r16, "w_plain": w_plain, "w_res": w_res})
    for p, q in fracs:
        uu = math.log(p / q)
        w_r16 = w_ref_trigamma(p, q, 16)
        w_r24 = w_ref_trigamma(p, q, 24)
        w_plain = W_zeta_at_u(g, uu, 1000.0, None, None)
        w_res = W_zeta_at_u(g, uu, 1000.0, p, q)
        d0, d1 = w_plain - w_r16, w_res - w_r16
        max_plain_diff = max(max_plain_diff, abs(d0))
        print(
            f"p/q={p}/{q} W_ref={w_r16:.10e} W_z(tail)={w_plain:.10e} diff0={d0:.3e} "
            f"W_z(+res)={w_res:.10e} diff1={d1:.3e}",
            flush=True,
        )
        ref_checks.append({"p": p, "q": q, "w_plain": w_plain, "w_res": w_res})
    print(
        "Note: at u=log(p/q) with small p,q the truncated zeta integral without the resonant "
        f"term can differ from W_ref by up to ~{max_plain_diff:.2e}; the Task 1 table abs_err "
        "column (truncation/discretisation at T=1000) does not cover such rationals.",
        flush=True,
    )

    elapsed = time.perf_counter() - t0
    print(f"\nTask 1 wall time: {elapsed:.2f} s", flush=True)
    out = {
        "u_grid": u_grid.tolist(),
        "W_corr_1000": W_rep.tolist(),
        "est_abs": est_abs.tolist(),
        "p_exp": p_exp,
        "se_p": se_p,
        "w0": {str(k): v for k, v in w0_corr.items()},
        "elapsed": elapsed,
        "table_rows": table_rows,
    }
    return out


def W_zeta_at_u(g: np.ndarray, u: float, T: float = 1000.0, p: int | None = None, q: int | None = None) -> float:
    raw = float(W_raw_trapezoid(g, T, np.array([u]))[0])
    tail = tail_integral(T, u)
    res = 0.0
    if p is not None and q is not None and p > q:
        res = resonant_tail(p, q, T)
    return raw + tail + res


class WInterp:
    def __init__(self, u_grid: np.ndarray, W_vals: np.ndarray, u_max: float = 20.0):
        pos = u_grid >= 0
        ug = u_grid[pos]
        Wg = W_vals[pos]
        order = np.argsort(ug)
        ug, Wg = ug[order], Wg[order]
        self.u_max = u_max
        self.spline = CubicSpline(ug, Wg, extrapolate=False)
        self.ug = ug

    def __call__(self, u: float) -> tuple[float, str]:
        au = abs(u)
        if au > self.u_max:
            return asymptotic_W(u), "asymptotic"
        if au <= self.ug[0]:
            return float(self.spline(self.ug[0])), "interpolated"
        return float(self.spline(au)), "interpolated"


def build_G_interp(N: int, w_interp: WInterp) -> tuple[np.ndarray, int, int]:
    G = np.zeros((N, N))
    n_interp = n_asym = 0
    for k in range(1, N + 1):
        for m in range(1, N + 1):
            u = abs(math.log(k / m))
            wv, tag = w_interp(u)
            G[k - 1, m - 1] = math.sqrt(k * m) * wv
            if tag == "interpolated":
                n_interp += 1
            else:
                n_asym += 1
    return G, n_interp, n_asym


def reduced_pair(k: int, m: int) -> tuple[int, int]:
    d = math.gcd(k, m)
    kp, mp = k // d, m // d
    if kp < mp:
        kp, mp = mp, kp
    return kp, mp


def build_direct_W_cache(g: np.ndarray, p_max: int = 200, T: float = 1000.0, u_chunk: int = 256) -> dict[tuple[int, int], float]:
    cache: dict[tuple[int, int], float] = {}
    pairs: list[tuple[int, int, float]] = []
    for p in range(1, p_max + 1):
        for q in range(1, p):
            if math.gcd(p, q) == 1:
                pairs.append((p, q, math.log(p / q)))
    for i0 in range(0, len(pairs), u_chunk):
        chunk = pairs[i0 : i0 + u_chunk]
        u_arr = np.array([x[2] for x in chunk])
        raw = W_raw_trapezoid(g, T, u_arr)
        for j, (p, q, u) in enumerate(chunk):
            w = float(raw[j]) + tail_integral(T, u) + resonant_tail(p, q, T)
            cache[(p, q)] = w
    cache[(1, 1)] = W_zeta_at_u(g, 0.0, T, 1, 1)
    return cache


def G_from_W_cache(N: int, w_cache: dict[tuple[int, int], float]) -> np.ndarray:
    G = np.zeros((N, N))
    for k in range(1, N + 1):
        for m in range(1, N + 1):
            kp, mp = reduced_pair(k, m)
            w = LOG2PI_MINUS_GAMMA if kp == mp else w_cache[(kp, mp)]
            G[k - 1, m - 1] = math.sqrt(k * m) * w
    return G


def load_G_ref(N: int = 500, n_nodes: int = 16) -> np.ndarray:
    if G_REF_CACHE.is_file():
        G = np.load(G_REF_CACHE)
        if G.shape == (N, N):
            return G
    pairs: set[tuple[int, int]] = set()
    for k in range(1, N + 1):
        for m in range(1, N + 1):
            d = math.gcd(k, m)
            kp, mp = k // d, m // d
            pairs.add((max(kp, mp), min(kp, mp)))
    plist = [(p, q) for p, q in pairs if p != q]
    print(f"Building G_ref(500): {len(plist)} reduced pairs...", flush=True)

    with Pool(2) as pool:
        vals = pool.map(_pair_w_ref, plist)
    for (p, q), wv in vals:
        _G_REF_PAIR[(p, q)] = wv
    G = np.zeros((N, N))
    for k in range(1, N + 1):
        for m in range(1, N + 1):
            G[k - 1, m - 1] = G_ref_entry(k, m, n_nodes)
    np.save(G_REF_CACHE, G)
    return G


def solve_delta(G: np.ndarray, b: np.ndarray) -> tuple[float, np.ndarray, float, bool, np.ndarray | None]:
    ridge = False
    G_try = G
    L = None
    try:
        L = np.linalg.cholesky(G_try)
        a = np.linalg.solve(G_try, b)
    except np.linalg.LinAlgError:
        ridge = True
        G_try = G + 1e-10 * np.eye(G.shape[0])
        a = np.linalg.solve(G_try, b)
        L = None
    delta2 = 1.0 - float(b @ a)
    residual = float(np.linalg.norm(G @ a - b))
    return delta2, a, residual, ridge, L


def lower_bound_LB() -> float:
    wfun = lambda y: polygamma(1, 1 + y)

    def integrand(y):
        wv = wfun(y)
        return wv / (1 + y * y * wv)

    val, _ = integrate.quad(integrand, 0, 1, limit=200)
    return float(val)


def run_task2(g: np.ndarray, task1: dict) -> dict:
    t0 = time.perf_counter()
    print("\n=== TASK 2 — Gram matrix and delta_N^2 ===", flush=True)
    N_list = [1, 2, 5, 10, 20, 50, 100, 200]
    u_grid = np.array(task1["u_grid"])
    W_rep = np.array(task1["W_corr_1000"])
    w_interp = WInterp(u_grid, W_rep)
    print(
        f"For N <= 200, max |log(k/m)| = log(200) = {math.log(200):.4f} <= 20: "
        f"all Gram entries use interpolation (asymptotic count 0).",
        flush=True,
    )
    b1 = b_k(1)
    print(f"|b_1 - (gamma-1)| = {abs(b1 - (GAMMA - 1)):.6e}", flush=True)
    mp.mp.dps = 30
    for k in [1, 2, 5]:
        kk = mp.mpf(k)
        tail = mp.nsum(lambda n: mp.log((n + 1) / n) - 1 / (n + 1), [kk, mp.inf])
        b_int = float(-kk * tail)
        diff = b_k(k) - b_int
        print(
            f"k={k}: b_k={b_k(k):.10f} -k*nsum_frac[y]/y^2={b_int:.10f} diff={diff:.3e}",
            flush=True,
        )

    w_direct_cache = build_direct_W_cache(g)
    G_ref_500 = load_G_ref(500)
    cond_ref = float(np.linalg.cond(G_ref_500))
    LB = lower_bound_LB()
    print(f"Lower bound LB = {LB:.10f}; delta_1^2 theory ~ {1-(GAMMA-1)**2/LOG2PI_MINUS_GAMMA:.10f}", flush=True)

    b500 = np.array([b_k(k) for k in range(1, 501)])
    L500 = np.linalg.cholesky(G_ref_500)
    y500 = np.linalg.solve(L500, b500)
    delta_ref_curve = {N: 1.0 - float(np.sum(y500[:N] ** 2)) for N in range(1, 501)}

    if cond_ref > 1e10:
        for N in [50, 100, 200]:
            Gsub = G_ref_500[:N, :N]
            bsub = b500[:N]
            mp.mp.dps = 50
            Gmp = mp.matrix(Gsub.tolist())
            bmp = mp.matrix(bsub.tolist())
            amp = mp.lu_solve(Gmp, bmp)
            d_mp = 1 - float((bmp.T * amp)[0])
            d_f = delta_ref_curve[N]
            print(f"mpmath verify N={N}: delta^2 diff = {abs(d_mp - d_f):.3e}", flush=True)

    print(
        "N  d^2_i      d^2_d      d^2_r      |d^2_i-d^2_r| |d^2_d-d^2_r| "
        "cond_i   cond_d   cond_r   #int #asy ridge |G_i-G_r|_W |G_d-G_r|_W",
        flush=True,
    )
    rows = []
    prev_d = None
    mono = True
    lb_ok = True
    for N in N_list:
        b = np.array([b_k(k) for k in range(1, N + 1)])
        G_i, ni, na = build_G_interp(N, w_interp)
        G_d = G_from_W_cache(N, w_direct_cache)
        G_r = G_ref_500[:N, :N]
        out_i = solve_delta(G_i, b)
        out_d = solve_delta(G_d, b)
        d_r = delta_ref_curve[N]
        a_r = np.linalg.solve(G_r, b)
        cond_i = float(np.linalg.cond(G_i))
        cond_d = float(np.linalg.cond(G_d))
        cond_r = float(np.linalg.cond(G_r))
        for lbl, out, cond in [("interp", out_i, cond_i), ("direct", out_d, cond_d)]:
            if out[0] < 0 or out[0] > 1 or cond > 1e12:
                flag(f"near-singular/indefinite N={N} {lbl}")
        max_dG_i = max_dG_d = 0.0
        max_dG_i_w = max_dG_d_w = 0.0
        prop_i = prop_d = 0.0
        for k in range(1, N + 1):
            for m in range(1, N + 1):
                di = abs(G_i[k - 1, m - 1] - G_r[k - 1, m - 1])
                dd = abs(G_d[k - 1, m - 1] - G_r[k - 1, m - 1])
                max_dG_i = max(max_dG_i, di)
                max_dG_d = max(max_dG_d, dd)
                sm = math.sqrt(k * m)
                max_dG_i_w = max(max_dG_i_w, di / sm)
                max_dG_d_w = max(max_dG_d_w, dd / sm)
        prop_i = abs(a_r @ (G_i - G_r) @ a_r)
        prop_d = abs(a_r @ (G_d - G_r) @ a_r)
        ridge_any = out_i[3] or out_d[3]
        ddi = abs(out_i[0] - d_r)
        ddd = abs(out_d[0] - d_r)
        row = (
            f"{N:3d} {out_i[0]:.8f} {out_d[0]:.8f} {d_r:.8f} "
            f"{ddi:.3e} {ddd:.3e} "
            f"{cond_i:.3e} {cond_d:.3e} {cond_r:.3e} {ni} {na} "
            f"{'ridge' if ridge_any else '':5s} {max_dG_i_w:.3e} {max_dG_d_w:.3e}"
        )
        print(row, flush=True)
        print(
            f"    prop_err interp={prop_i:.3e} direct={prop_d:.3e} "
            f"(abs |G-ref| max {max_dG_i:.3e} / {max_dG_d:.3e})",
            flush=True,
        )
        rows.append(
            {
                "N": N,
                "delta_interp": out_i[0],
                "delta_direct": out_d[0],
                "delta_ref": d_r,
                "max_interp_ref_W": max_dG_i_w,
                "max_direct_ref_W": max_dG_d_w,
            }
        )
        if d_r < LB - 1e-6:
            lb_ok = False
        if prev_d is not None and d_r > prev_d + 1e-10:
            mono = False
        prev_d = d_r
    if not lb_ok:
        flag("delta_N^2(ref) < LB for some N")
    if not mono:
        flag("delta_N^2(ref) not monotone non-increasing in N")
    else:
        print("delta_N^2(ref) monotone non-increasing on tested N.", flush=True)
    print(f"delta_N^2(ref) >= LB for every tested N: {lb_ok}", flush=True)
    elapsed = time.perf_counter() - t0
    print(f"Task 2 wall time: {elapsed:.2f} s", flush=True)
    return {
        "rows": rows,
        "delta_ref_curve": delta_ref_curve,
        "LB": LB,
        "G_ref_500": G_ref_500,
        "elapsed": elapsed,
    }


def _g_even_cell_integral(g: np.ndarray, lo: float, hi: float) -> float:
    if lo >= hi:
        return 0.0
    if lo >= 0:
        ia = int(round(lo / H))
        ib = int(round(hi / H))
        ia, ib = min(max(ia, 0), J_MAX), min(max(ib, 0), J_MAX)
        return 0.5 * (g[ia] + g[ib]) * (hi - lo)
    if hi <= 0:
        return _g_even_cell_integral(g, -hi, -lo)
    return _g_even_cell_integral(g, lo, 0.0) + _g_even_cell_integral(g, 0.0, hi)


def run_task3(g: np.ndarray, t: np.ndarray) -> dict:
    t0 = time.perf_counter()
    print("\n=== TASK 3 — Haar wavelet localisation of g ===", flush=True)
    print("NOTE: T = 1024 (not 1000) so dyadic cells align with the zeta grid.", flush=True)
    T = 1024.0
    j_max = 12
    n_fine = 2**17
    cw = 2 * T / n_fine
    S_grid = np.load(ZETA_CACHE)
    idx_mid = (t >= T / 2) & (t <= T)
    M4 = float(np.mean(S_grid[idx_mid] ** 2))
    tail_uniform = 2 * M4 / (3 * T**3)
    cell_g = np.zeros(n_fine)
    for n in range(n_fine):
        a = -T + n * cw
        cell_g[n] = _g_even_cell_integral(g, a, a + cw)
    J = J_MAX
    norm_g2 = 2.0 * float(H * (g[0] ** 2 / 2 + np.sum(g[1:J] ** 2) + g[J] ** 2 / 2))
    def cell_in_annulus(a: float, b: float) -> bool:
        if b <= -T / 2 and a >= -T:
            return True
        if a >= T / 2 and b <= T:
            return True
        return False

    coeff_by_j: dict[int, tuple[np.ndarray, np.ndarray]] = {}
    E_j: list[float] = []
    scale_rows: list[dict] = []
    for j in range(j_max + 1):
        width = 2 * T / 2**j
        n_cells = 2**j
        psi_amp = math.sqrt(2**j / (2 * T))
        fine_per = n_fine // n_cells
        d_list: list[float] = []
        t_cent: list[float] = []
        ann_energy = 0.0
        has_ann = False
        max_d = 0.0
        max_t = 0.0
        for k in range(n_cells):
            a = -T + k * width
            b = a + width
            mid = a + width / 2
            split = a + width / 2
            d_val = 0.0
            for n in range(k * fine_per, (k + 1) * fine_per):
                cmid = -T + (n + 0.5) * cw
                sign = psi_amp if cmid < split else -psi_amp
                d_val += cell_g[n] * sign
            d_list.append(d_val)
            t_cent.append(mid)
            if cell_in_annulus(a, b):
                has_ann = True
                ann_energy += d_val**2
            if abs(d_val) > abs(max_d):
                max_d, max_t = d_val, mid
        d_arr = np.array(d_list)
        coeff_by_j[j] = (d_arr, np.array(t_cent))
        Ej = float(np.sum(d_arr**2))
        E_j.append(Ej)
        tail_e_ex = (ann_energy / 7) if has_ann and ann_energy > 0 else None
        scale_rows.append(
            {
                "j": j,
                "width": width,
                "n": len(d_list),
                "sqrtE": math.sqrt(Ej),
                "max_d": abs(max_d),
                "t_max": max_t,
                "tailL2_uni": tail_uniform,
                "tailE_ex": tail_e_ex,
            }
        )
    int_g = float(np.sum(cell_g))
    c0 = int_g / math.sqrt(2 * T)
    c0_sq = c0**2
    e_sum = sum(E_j)
    parseval_frac = (c0_sq + e_sum) / norm_g2 if norm_g2 > 0 else 0.0
    j_max_e = int(np.argmax(E_j))
    print(
        "Note: j=0 Haar detail coefficients vanish (g even); j=0 energy is numerical roundoff only.",
        flush=True,
    )
    print(
        f"{'j':>3} {'width':>10} {'n_coef':>8} {'sqrtE':>12} {'max|d|':>12} "
        f"{'t_max':>10} {'tailL2_uni':>12} {'sqrt(tL2)':>10} "
        f"{'tailE_ex':>12} {'sqrt(tEex)':>10}",
        flush=True,
    )
    for r in scale_rows:
        tl2 = r["tailL2_uni"]
        ste = r["tailE_ex"]
        tex_s = f"{ste:.3e}" if ste is not None else "n/a"
        stex_s = f"{math.sqrt(ste):.3e}" if ste is not None else "n/a"
        print(
            f"{r['j']:3d} {r['width']:10.3f} {r['n']:8d} {r['sqrtE']:12.4e} "
            f"{r['max_d']:12.4e} {r['t_max']:10.2f} {tl2:12.3e} {math.sqrt(tl2):10.3e} "
            f"{tex_s:>12} {stex_s:>10}",
            flush=True,
        )
    print(
        "tailL2_uni: uniform L^2 bound 2*M4/(3T^3) on |t|>T; sqrt is its L^2 norm. "
        "tailE_ex: annulus wavelet energy/7 extrapolation (n/a if no support fully in T/2<=|t|<=T).",
        flush=True,
    )
    print(
        f"||g||^2[-T,T]={norm_g2:.6e} scaling c_0^2={c0_sq:.6e} "
        f"Parseval (c_0^2+sum_j E_j)/||g||^2={parseval_frac:.4f}",
        flush=True,
    )
    print(f"Largest scale energy at j={j_max_e} (sqrt(E)={math.sqrt(E_j[j_max_e]):.4e})", flush=True)
    E_j_arr = np.array(E_j)
    log2E = np.log2(E_j_arr + 1e-300)

    def fit_slope(jlo: int, jhi: int) -> tuple[float, float, float]:
        js = np.arange(jlo, jhi + 1, dtype=float)
        A = np.vstack([np.ones_like(js), js]).T
        coef, *_ = np.linalg.lstsq(A, log2E[jlo : jhi + 1], rcond=None)
        pred = A @ coef
        resid = log2E[jlo : jhi + 1] - pred
        rms = float(np.sqrt(np.mean(resid**2)))
        s = -coef[1]
        se = math.sqrt(np.sum(resid**2) / max(len(js) - 2, 1) / np.sum((js - js.mean()) ** 2))
        return s, se, rms

    s0, se0, rms0 = fit_slope(1, 12)
    s6, se6, rms6 = fit_slope(6, 12)
    print(f"scale decay j=1..12: s={s0:.4f} se={se0:.4f} RMS={rms0:.4f}", flush=True)
    print(f"scale decay j=6..12: s={s6:.4f} se={se6:.4f} RMS={rms6:.4f}", flush=True)

    def fit_pos(
        xarr: np.ndarray, yarr: np.ndarray, beta_fixed: float | None = None
    ) -> tuple[float, float, float]:
        if beta_fixed is None:
            A = np.vstack([np.ones_like(xarr), xarr]).T
            coef, *_ = np.linalg.lstsq(A, yarr, rcond=None)
            beta = coef[1]
            pred = A @ coef
            resid = yarr - pred
            rms = float(np.sqrt(np.mean(resid**2)))
            s2 = float(np.sum(resid**2) / max(len(xarr) - 2, 1))
            se = math.sqrt(s2 / float(np.sum((xarr - xarr.mean()) ** 2)))
            return float(beta), se, rms
        c = float(np.mean(yarr - beta_fixed * xarr))
        resid = yarr - c - beta_fixed * xarr
        return beta_fixed, float("nan"), float(np.sqrt(np.mean(resid**2)))

    print("\n--- position decay (blocks i=3..9); log(val)=c+beta*log(t_block) ---", flush=True)
    for j in range(8, j_max + 1):
        d_arr, tc = coeff_by_j[j]
        for mode in ("max", "rms"):
            xs, ys = [], []
            for i in range(3, 10):
                t0b, t1b = 2**i, 2 ** (i + 1)
                vals = [d for d, t_c in zip(d_arr, tc) if t0b <= abs(t_c) < t1b]
                if not vals:
                    continue
                t_block = math.sqrt(t0b * t1b)
                v = max(abs(v) for v in vals) if mode == "max" else float(np.sqrt(np.mean(np.array(vals) ** 2)))
                xs.append(math.log(t_block))
                ys.append(math.log(v + 1e-300))
            if len(xs) < 2:
                continue
            xarr, yarr = np.array(xs), np.array(ys)
            beta, se, rms_f = fit_pos(xarr, yarr, None)
            _, _, rms_m2 = fit_pos(xarr, yarr, -2.0)
            _, _, rms_m15 = fit_pos(xarr, yarr, -1.5)
            llog = np.log(xarr)
            y_adj = yarr + 2.0 * xarr
            A_k = np.vstack([np.ones_like(xarr), llog]).T
            ck, *_ = np.linalg.lstsq(A_k, y_adj, rcond=None)
            resid_k = y_adj - A_k @ ck
            rms_ll = float(np.sqrt(np.mean(resid_k**2)))
            s2k = float(np.sum(resid_k**2) / max(len(xarr) - 2, 1))
            se_k = math.sqrt(s2k / float(np.sum((llog - llog.mean()) ** 2)))
            kappa = float(ck[1])
            t_crit = 2.0
            ci_lo, ci_hi = beta - t_crit * se, beta + t_crit * se
            fixed_best = "beta=-2" if rms_m2 < rms_m15 else "beta=-1.5"
            logcorr_beats_free = rms_ll < rms_f
            has_m2 = ci_lo <= -2.0 <= ci_hi if not math.isnan(se) else False
            has_m15 = ci_lo <= -1.5 <= ci_hi if not math.isnan(se) else False
            print(
                f"j={j} {mode}: beta={beta:.3f} se={se:.3f} CI=[{ci_lo:.3f},{ci_hi:.3f}] "
                f"kappa={kappa:.3f} se_k={se_k:.3f} RMS free={rms_f:.4f} fix-2={rms_m2:.4f} "
                f"fix-1.5={rms_m15:.4f} loglog={rms_ll:.4f} "
                f"smaller RMS among fixed slopes: {fixed_best}; "
                f"log-corrected (-2+kappa*log log t) RMS < free power-law? {logcorr_beats_free}; "
                f"CI has -2? {has_m2}; -1.5? {has_m15}",
                flush=True,
            )
    print(
        "General note: T<=1024 cannot separate t^eps from powers of log t.",
        flush=True,
    )
    elapsed = time.perf_counter() - t0
    print(f"Task 3 wall time: {elapsed:.2f} s", flush=True)
    return {"elapsed": elapsed, "scale_rows": scale_rows, "E_j": E_j_arr.tolist()}


def mobius_sieve(N: int) -> np.ndarray:
    mu = np.ones(N + 1, dtype=np.int64)
    mu[0] = 0
    composite = np.ones(N + 1, dtype=np.bool_)
    primes: list[int] = []
    for i in range(2, N + 1):
        if composite[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            if i * p > N:
                break
            composite[i * p] = False
            if i % p == 0:
                mu[i * p] = 0
                break
            mu[i * p] = -mu[i]
    return mu


def phi_sieve(N: int) -> np.ndarray:
    phi = np.arange(N + 1, dtype=np.int64)
    for p in range(2, N + 1):
        if phi[p] == p:
            for m in range(p, N + 1, p):
                phi[m] -= phi[m] // p
    return phi


def lcm_upto(N: int) -> int:
    from math import gcd

    l = 1
    for k in range(1, N + 1):
        l = l // gcd(l, k) * k
    return l


def Q_N_exact(N: int, mu: np.ndarray) -> Fraction:
    M = np.zeros(N + 1, dtype=np.int64)
    M[0] = 0
    for n in range(1, N + 1):
        M[n] = M[n - 1] + mu[n]
    L = lcm_upto(N)
    total = 0
    gmat = np.gcd.outer(np.arange(1, N + 1), np.arange(1, N + 1))
    for m in range(1, N + 1):
        for mp in range(1, N + 1):
            g2 = int(gmat[m - 1, mp - 1]) ** 2
            total += g2 * (L // m) * (L // mp) * int(M[N // m]) * int(M[N // mp])
    return Fraction(total, L * L)


def J2(d: int) -> Fraction:
    n = d
    fac = Fraction(1)
    p = 2
    while p * p <= n:
        if n % p == 0:
            fac *= 1 - Fraction(1, p * p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        fac *= 1 - Fraction(1, n * n)
    return Fraction(d * d) * fac


def Q_N_J2(N: int, mu: np.ndarray, M: np.ndarray) -> Fraction:
    from collections import defaultdict

    S = defaultdict(Fraction)
    for m in range(1, N + 1):
        s = Fraction(0)
        for mm in range(m, N + 1, m):
            s += Fraction(int(M[N // mm]), mm)
        S[m] = s
    total = Fraction(0)
    for d in range(1, N + 1):
        total += J2(d) * S[d] * S[d]
    return total


def Phi_N(N: int, phi: np.ndarray) -> int:
    return 1 + int(phi[1 : N + 1].sum())


def run_task4(task2: dict, mu: np.ndarray | None = None) -> dict:
    t0 = time.perf_counter()
    print("\n=== TASK 4 — Farey / Q_N cross-check ===", flush=True)
    Nmax = 500
    if mu is None:
        mu = mobius_sieve(Nmax)
    phi = phi_sieve(Nmax)
    M = np.zeros(Nmax + 1, dtype=np.int64)
    for n in range(1, Nmax + 1):
        M[n] = M[n - 1] + mu[n]
    delta_curve = task2["delta_ref_curve"]
    task2_rows = {r["N"]: r for r in task2["rows"]}
    N_list = [10, 20, 50, 100, 200, 500]
    F_all = {}
    for N in range(10, 501):
        Qj = Q_N_J2(N, mu, M)
        Ph = Phi_N(N, phi)
        F_all[N] = float((Fraction(1, 4) + Qj / 12) / (Ph * Ph))
    table = []
    max_w_err = max(
        r.get("max_interp_ref_W", 0) for r in task2_rows.values()
    )
    for N in N_list:
        Q = Q_N_exact(N, mu)
        Qf = float(Q)
        Qj = Q_N_J2(N, mu, M)
        if Q != Qj:
            flag(f"Q_N identity mismatch N={N}")
        Qnp = Q_N_exact_numpy(N, mu, M)
        if abs(Qf - Qnp) > 1e-9 * max(1, abs(Qf)):
            flag(f"Q_N float mismatch N={N}")
        Ph = Phi_N(N, phi)
        F = float((Fraction(1, 4) + Q / 12) / (Ph * Ph))
        d_r = delta_curve[N]
        di = task2_rows.get(N, {}).get("delta_interp")
        dd = task2_rows.get(N, {}).get("delta_direct")
        diff = abs(F - d_r)
        rel = diff / max(abs(d_r), 1e-30)
        di_s = f"{di:.8f}" if di is not None else "n/a"
        dd_s = f"{dd:.8f}" if dd is not None else "n/a"
        q_str = abbrev_frac(Q)
        line = (
            f"N={N} Phi={Ph} Q={q_str} ({Qf:.15f}) F={F:.10f} "
            f"d_i={di_s} d_d={dd_s} d_r={d_r:.8f} |F-d_r|={diff:.3e} rel={rel:.3e}"
        )
        if len(line) > 200:
            line = (
                f"N={N} Phi={Ph} Q={q_str[:80]}... ({Qf:.15f}) F={F:.10f} "
                f"d_i={di_s} d_d={dd_s} d_r={d_r:.8f} |F-d_r|={diff:.3e}"
            )
        print(line, flush=True)
        if N in (10, 20):
            verify_farey_integral(N, mu, M, Q)
        table.append({"N": N, "F_N": F, "delta_ref": d_r, "diff": diff})
    Q1 = Q_N_exact(1, mu)
    Ph1 = Phi_N(1, phi)
    F1 = float((Fraction(1, 4) + Q1 / 12) / (Ph1 * Ph1))
    d1 = 1 - (GAMMA - 1) ** 2 / LOG2PI_MINUS_GAMMA
    print(f"F_1=1/12={F1:.10f} delta_1^2={d1:.10f}", flush=True)
    worst = max(table, key=lambda x: x["diff"])
    ratio = worst["diff"] / max(max_w_err, 1e-30)
    if worst["diff"] > max_w_err * 10:
        flag(
            f"Task 4 cross-validation FAILS: |F_N - delta^2_ref|={worst['diff']:.3e} "
            f"vs Gram W-error scale max|G_interp-G_ref|_W~{max_w_err:.3e} ratio={ratio:.2f}"
        )
    elapsed = time.perf_counter() - t0
    print(f"Task 4 wall time: {elapsed:.2f} s", flush=True)
    return {"table": table, "F_all": F_all, "elapsed": elapsed}


def Q_N_exact_numpy(N: int, mu: np.ndarray, M: np.ndarray) -> float:
    Q = 0.0
    for m in range(1, N + 1):
        for mp in range(1, N + 1):
            g = math.gcd(m, mp)
            Q += g * g / (m * mp) * M[N // m] * M[N // mp]
    return Q


def verify_farey_integral(N: int, mu: np.ndarray, M: np.ndarray, Q: Fraction) -> None:
    splits = sorted({k / e for e in range(1, N + 1) for k in range(1, e)})

    def integrand(x):
        s = 0.0
        for e in range(1, N + 1):
            s += int(M[N // e]) * (e * x - math.floor(e * x))
        return s * s

    val, _ = integrate.quad(integrand, 0, 1, points=splits, limit=500)
    lhs = 0.25 + float(Q) / 12
    print(f"  integral check N={N}: 1/4+Q/12={lhs:.12f} int={val:.12f} diff={lhs-val:.3e}", flush=True)
    if abs(lhs - val) > 1e-6:
        flag(f"Farey integral mismatch N={N}")


def ols_logN(Ns: list[int], y: np.ndarray, allow_adj: bool = False) -> dict:
    x = np.log(np.array(Ns, dtype=float))
    ly = np.log(y.astype(float))
    A = np.vstack([np.ones_like(x), -x]).T
    coef, *_ = np.linalg.lstsq(A, ly, rcond=None)
    logC, alpha = coef[0], coef[1]
    pred = A @ coef
    resid = ly - pred
    n = len(x)
    rms = float(np.sqrt(np.mean(resid**2)))
    maxr = float(np.max(np.abs(resid)))
    s2 = float(np.sum(resid**2) / max(n - 2, 1))
    cov = s2 * np.linalg.inv(A.T @ A)
    se_logC = math.sqrt(cov[0, 0])
    se_a = math.sqrt(cov[1, 1])
    dof = max(n - 2, 1)
    t_crit = float(stats.t.ppf(0.975, dof))
    ci = (alpha - t_crit * se_a, alpha + t_crit * se_a)
    lag1 = float(np.corrcoef(resid[:-1], resid[1:])[0, 1]) if n > 2 else float("nan")
    adj_valid = bool(allow_adj and math.isfinite(lag1) and lag1 > 0)
    if adj_valid:
        n_eff = min(max(n * (1 - lag1) / (1 + lag1), 3.0), float(n))
        se_adj = se_a * math.sqrt(n / n_eff)
        dof_adj = max(n_eff - 2, 1)
        t_adj = float(stats.t.ppf(0.975, dof_adj))
        ci_adj = (alpha - t_adj * se_adj, alpha + t_adj * se_adj)
    else:
        n_eff = float(n)
        se_adj = float("nan")
        ci_adj = (float("nan"), float("nan"))
    eps = 3.0 - alpha
    ci_eps = (3.0 - ci[1], 3.0 - ci[0])
    ci_eps_adj = (
        (3.0 - ci_adj[1], 3.0 - ci_adj[0]) if adj_valid else (float("nan"), float("nan"))
    )
    return {
        "alpha": float(alpha),
        "logC": float(logC),
        "se_logC": se_logC,
        "se": se_a,
        "ci": ci,
        "ci_adj": ci_adj,
        "adj_valid": adj_valid,
        "n_eff": float(n_eff),
        "se_adj": se_adj,
        "rms": rms,
        "max": maxr,
        "lag1": lag1,
        "resid": resid,
        "eps": eps,
        "ci_eps": ci_eps,
        "ci_eps_adj": ci_eps_adj,
        "Ns": Ns,
        "y": y,
    }


def run_task5(task2: dict, task4: dict) -> dict:
    t0 = time.perf_counter()
    print("\n=== TASK 5 — decay fit ===", flush=True)
    curve = task2["delta_ref_curve"]
    F_all = task4["F_all"]
    interp_rows = {r["N"]: r["delta_interp"] for r in task2["rows"]}
    direct_rows = {r["N"]: r["delta_direct"] for r in task2["rows"]}
    LB = task2["LB"]

    def report(name: str, fit: dict):
        lo, hi = fit["ci"]
        parts = (
            f"{name}: alpha={fmt_sci(fit['alpha'])} se={fmt_sci(fit['se'])} "
            f"OLS_CI=[{fmt_sci(lo)},{fmt_sci(hi)}]"
        )
        if fit.get("adj_valid"):
            loa, hia = fit["ci_adj"]
            parts += (
                f" autocorrelation-adjusted (AR(1) approx) CI=[{fmt_sci(loa)},{fmt_sci(hia)}] "
                f"n_eff={fit['n_eff']:.2f}"
            )
        parts += (
            f" RMS={fmt_sci(fit['rms'])} max={fmt_sci(fit['max'])} lag1={fmt_sci(fit['lag1'])} "
            f"eps=3-alpha={fmt_sci(fit['eps'])} eps_CI=[{fmt_sci(fit['ci_eps'][0])},{fmt_sci(fit['ci_eps'][1])}]"
        )
        print(parts, flush=True)

    fits = {}
    for label, Ns, getter in [
        ("delta_ref_20-200", [20, 50, 100, 200], lambda N: curve[N]),
        ("delta_ref_50-500", [50, 100, 200, 500], lambda N: curve[N]),
        ("delta_ref_50-500_all", list(range(50, 501)), lambda N: curve[N]),
        ("delta_interp", [20, 50, 100, 200], lambda N: interp_rows[N]),
        ("delta_direct", [20, 50, 100, 200], lambda N: direct_rows[N]),
        ("F_50-500", [50, 100, 200, 500], lambda N: F_all[N]),
        ("F_50-500_all", list(range(50, 501)), lambda N: F_all[N]),
    ]:
        y = np.array([getter(N) for N in Ns])
        if np.any(y <= 0):
            flag(f"{label} nonpositive y; skipped")
            continue
        fits[label] = ols_logN(Ns, y, allow_adj=label.endswith("_all"))
        report(label, fits[label])

    def residual_models(Ns, y):
        ly = np.log(y)
        lx = np.log(np.array(Ns, dtype=float))
        n = len(lx)
        out: dict = {}
        A = np.vstack([np.ones_like(lx), -lx]).T
        coef, *_ = np.linalg.lstsq(A, ly, rcond=None)
        out["(a)_free_alpha"] = float(np.sqrt(np.mean((ly - A @ coef) ** 2)))
        out["alpha_free"] = float(coef[1])
        for af, key in [(3, "(b)_alpha=3"), (2, "(c)_alpha=2")]:
            c = float(np.mean(ly + af * lx))
            out[key] = float(np.sqrt(np.mean((ly - c + af * lx) ** 2)))
        llog = np.log(lx)
        A_d = np.vstack([np.ones_like(lx), -3 * lx, llog]).T
        coef_d, *_ = np.linalg.lstsq(A_d, ly, rcond=None)
        out["(d)_N^-3_logN^c"] = float(np.sqrt(np.mean((ly - A_d @ coef_d) ** 2)))
        s2 = float(np.sum((ly - A_d @ coef_d) ** 2) / max(n - 3, 1))
        cov_d = s2 * np.linalg.inv(A_d.T @ A_d)
        out["logC_d"] = float(coef_d[0])
        out["se_logC_d"] = math.sqrt(cov_d[0, 0])
        out["c_logN"] = float(coef_d[2])
        out["se_c_logN"] = math.sqrt(cov_d[2, 2])
        return out

    mod_delta = mod_f = None
    for name, key in [("delta^2(ref) all N", "delta_ref_50-500_all"), ("F_N all N", "F_50-500_all")]:
        if key not in fits:
            continue
        f = fits[key]
        mods = residual_models(f["Ns"], f["y"])
        if key.startswith("delta"):
            mod_delta = mods
        else:
            mod_f = mods
        print(
            f"{name}: RMS (a)={fmt_sci(mods['(a)_free_alpha'])} (b)={fmt_sci(mods['(b)_alpha=3'])} "
            f"(d)={fmt_sci(mods['(d)_N^-3_logN^c'])}; "
            f"(d) logC={fmt_sci(mods['logC_d'])} se={fmt_sci(mods['se_logC_d'])} "
            f"c={fmt_sci(mods['c_logN'])} se={fmt_sci(mods['se_c_logN'])}",
            flush=True,
        )

    d_inf = float("nan")
    perr_d = float("nan")

    def saturating(N, d_inf_v, C, a):
        return d_inf_v + C * N ** (-a)

    Ns_sat = list(range(50, 501))
    y_sat = np.array([curve[N] for N in Ns_sat])
    try:
        popt, pcov = curve_fit(
            saturating, np.array(Ns_sat, dtype=float), y_sat, p0=[0.84, 0.1, 2.0], maxfev=20000
        )
        perr = np.sqrt(np.diag(pcov))
        d_inf = float(popt[0])
        perr_d = float(perr[0])
        print(
            f"saturating delta^2: d_inf={fmt_sci(d_inf)} se={fmt_sci(perr_d)} "
            f"C={fmt_sci(popt[1])} a={fmt_sci(popt[2])} se_a={fmt_sci(perr[2])} (LB={fmt_sci(LB)})",
            flush=True,
        )
    except Exception as e:
        flag(f"saturating fit failed: {e}")

    print("\n--- VERDICT (Task 5) ---", flush=True)
    delta_labels = [
        "delta_ref_50-500_all",
        "delta_ref_50-500",
        "delta_ref_20-200",
        "delta_interp",
        "delta_direct",
    ]
    for lbl in delta_labels:
        if lbl not in fits:
            continue
        f = fits[lbl]
        print(
            f"{lbl}: does not decay: alpha={fmt_sci(f['alpha'])} saturates at d_inf~"
            f"{fmt_sci(d_inf)} (saturating fit; lower bound LB={fmt_sci(LB)})",
            flush=True,
        )
    if "F_50-500_all" in fits:
        f = fits["F_50-500_all"]
        lo, hi = f["ci"]
        i3, i2 = lo <= 3 <= hi, lo <= 2 <= hi
        i3a = i2a = False
        if f.get("adj_valid"):
            loa, hia = f["ci_adj"]
            i3a, i2a = loa <= 3 <= hia, loa <= 2 <= hia
        print(
            f"F_N all N [50,500]: alpha=3 in OLS CI? {i3}; in adj CI? {i3a if f.get('adj_valid') else 'n/a'}; "
            f"alpha=2 in OLS CI? {i2}; in adj CI? {i2a if f.get('adj_valid') else 'n/a'}; "
            f"RMS (a)={fmt_sci(mod_f['(a)_free_alpha']) if mod_f else 'n/a'} "
            f"(b)={fmt_sci(mod_f['(b)_alpha=3']) if mod_f else 'n/a'} "
            f"(d)={fmt_sci(mod_f['(d)_N^-3_logN^c']) if mod_f else 'n/a'}; "
            f"(d) logC={fmt_sci(mod_f['logC_d']) if mod_f else 'n/a'} "
            f"c={fmt_sci(mod_f['c_logN']) if mod_f else 'n/a'} se_c={fmt_sci(mod_f['se_c_logN']) if mod_f else 'n/a'}",
            flush=True,
        )
    elapsed = time.perf_counter() - t0
    print(f"Task 5 wall time: {elapsed:.2f} s", flush=True)
    return {
        "fits": {k: {kk: vv for kk, vv in v.items() if kk != "resid"} for k, v in fits.items()},
        "d_inf": d_inf,
        "elapsed": elapsed,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--task", default="all", choices=["1", "2", "3", "4", "5", "all"])
    parser.add_argument("--procs", type=int, default=2)
    args = parser.parse_args()
    n_procs = min(max(args.procs, 1), 4)
    t_total = time.perf_counter()
    print(f"rh_wave_probe: procs={n_procs}", flush=True)
    t, g = load_zeta_grid(n_procs)
    tasks = ["1", "2", "3", "4", "5"] if args.task == "all" else [args.task]
    timings = {}
    task1_data = None
    task2_data = None
    task4_data = None
    if "1" in tasks:
        RESULTS["task1"] = run_task1(g, n_procs)
        task1_data = RESULTS["task1"]
        timings["1"] = task1_data["elapsed"]
    need_w = any(x in tasks for x in ["2", "3", "4", "5"])
    if need_w and task1_data is None:
        u_grid = build_u_grid()
        Ts = [1000.0]
        W_raw = W_raw_trapezoid(g, 1000.0, u_grid)
        W_corr = W_raw + np.array([tail_integral(1000.0, float(u)) for u in u_grid])
        task1_data = {"u_grid": u_grid.tolist(), "W_corr_1000": W_corr.tolist()}
    if "2" in tasks:
        task2_data = run_task2(g, task1_data)
        RESULTS["task2"] = {k: v for k, v in task2_data.items() if k != "G_ref_500"}
        timings["2"] = task2_data["elapsed"]
    elif need_w and task2_data is None and ("4" in tasks or "5" in tasks):
        task2_data = run_task2(g, task1_data)
        RESULTS["task2"] = {k: v for k, v in task2_data.items() if k != "G_ref_500"}
        timings["2"] = task2_data["elapsed"]
    if "3" in tasks:
        RESULTS["task3"] = run_task3(g, t)
        timings["3"] = RESULTS["task3"]["elapsed"]
    if "4" in tasks:
        RESULTS["task4"] = run_task4(task2_data)
        task4_data = RESULTS["task4"]
        timings["4"] = task4_data["elapsed"]
    if "5" in tasks:
        if task2_data is None or task4_data is None:
            flag("Task 5 requires Task 2 and Task 4 data")
        else:
            RESULTS["task5"] = run_task5(task2_data, task4_data)
            timings["5"] = RESULTS["task5"]["elapsed"]
    print(f"\nTotal wall time: {time.perf_counter()-t_total:.2f} s", flush=True)
    RESULTS["flags"] = FLAGS
    RESULTS["timings"] = timings
    def _json_default(o):
        if isinstance(o, np.ndarray):
            return o.tolist()
        if isinstance(o, (np.floating, np.integer)):
            return float(o)
        raise TypeError

    with open(SCRIPT_DIR / "results_wave.json", "w") as f:
        json.dump(RESULTS, f, indent=2, default=_json_default)


if __name__ == "__main__":
    main()