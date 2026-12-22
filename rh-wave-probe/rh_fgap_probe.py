#!/usr/bin/env python3
"""Exploratory localisation probe for the tail of g(t) = |zeta(1/2+it)|^2 / (1/4+t^2).

This is an exploratory numerical probe only. It does not prove or disprove RH,
and it does not decide any pointwise bound for |zeta(1/2+it)|.
"""

from __future__ import annotations

import math
import os
import time
from concurrent.futures import ProcessPoolExecutor

import mpmath as mp
import numpy as np

CACHE_DIR = os.environ.get("RH_PROBE_CACHE", "/tmp/rh_probe")
HERE = os.path.dirname(os.path.abspath(__file__))
R_LIST = (10.0, 50.0, 200.0, 1000.0)
DT = 0.01


def _fp_chunk(payload):
    i0, n, dt = payload
    out = np.empty(n, dtype=np.float64)
    for j in range(n):
        t = (i0 + j) * dt
        z = float(mp.fp.siegelz(t))
        out[j] = z * z
    return i0, out


def load_or_build_grid(T=2000.0, dt=DT):
    """Need t up to 2*R for R=1000, so T>=2000."""
    path = os.path.join(CACHE_DIR, f"zeta2_fgap_T{T:g}_dt{dt:g}.npy")
    n = int(round(T / dt)) + 1
    t = np.arange(n, dtype=np.float64) * dt
    if os.path.exists(path):
        z = np.load(path)
        if z.shape == (n,):
            return t, z
    # reuse the Task 1 base grid when it covers [0, 1000]
    base = os.path.join(CACHE_DIR, "zeta2_T1000_dt0.01_dps15.npy")
    if T <= 1000.0 and os.path.exists(base):
        z = np.load(base)
        if z.shape == (n,):
            return t, z

    workers = max(1, min(4, os.cpu_count() or 1))
    chunk = max(400, n // (workers * 8))
    payloads = []
    i = 0
    while i < n:
        m = min(chunk, n - i)
        payloads.append((i, m, dt))
        i += m
    z = np.empty(n, dtype=np.float64)
    t0 = time.perf_counter()
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for i0, vals in pool.map(_fp_chunk, payloads, chunksize=1):
            z[i0 : i0 + len(vals)] = vals
    # spot-check
    mp.mp.dps = 15
    maxdiff = 0.0
    for idx in (0, n // 2, n - 1):
        ref = float(mp.siegelz(float(t[idx]))) ** 2
        maxdiff = max(maxdiff, abs(ref - float(z[idx])))
    np.save(path, z)
    print(
        f"tabulated |zeta|^2 to T={T:g} in {time.perf_counter()-t0:.1f}s; "
        f"fp spot-check maxdiff={maxdiff:.3e}",
        flush=True,
    )
    return t, z


def smooth_window(t, R):
    """Compact smooth window equal to 1 on [R, 2R] with short cosine tapers.

    The taper width is 0.1 R, inside [0.9 R, R] and [2R, 2.1 R].
    """
    t = np.asarray(t, dtype=np.float64)
    a = np.abs(t)
    w = np.zeros_like(a)
    left0, left1 = 0.9 * R, R
    right0, right1 = 2.0 * R, 2.1 * R
    mid = (a >= left1) & (a <= right0)
    w[mid] = 1.0
    left = (a >= left0) & (a < left1)
    w[left] = 0.5 * (1.0 - np.cos(np.pi * (a[left] - left0) / (left1 - left0)))
    right = (a > right0) & (a <= right1)
    w[right] = 0.5 * (1.0 + np.cos(np.pi * (a[right] - right0) / (right1 - right0)))
    return w


def main():
    print("=" * 78)
    print("TASK 6 — exploratory localisation probe")
    print("Label: exploratory. The numbers do not prove or disprove RH.")
    print("=" * 78)
    Tneed = 2.1 * max(R_LIST)
    t, zeta2 = load_or_build_grid(T=Tneed, dt=DT)
    g = zeta2 / (0.25 + t * t)

    rows = []
    print(
        f"{'R':>8} {'L2 mass g':>14} {'windowed L2':>14} {'mean |zeta|^2':>14} "
        f"{'max |zeta|^2':>14} {'mean/log R':>12}"
    )
    for R in R_LIST:
        # two-sided interval |t| in [R, 2R]
        mask = (t >= R) & (t <= 2.0 * R)
        # include negative side by doubling, since the grid is one-sided and g is even
        l2 = 2.0 * float(np.trapezoid(g[mask] ** 2, t[mask]))
        # windowed mass on the tapered support
        support = (t >= 0.9 * R) & (t <= 2.1 * R)
        ww = smooth_window(t[support], R)
        windowed = 2.0 * float(np.trapezoid((g[support] * ww) ** 2, t[support]))
        mean_z = float(np.trapezoid(zeta2[mask], t[mask]) / R)
        max_z = float(np.max(zeta2[mask]))
        rows.append(
            {
                "R": R,
                "l2_mass": l2,
                "windowed_l2": windowed,
                "mean_zeta2": mean_z,
                "max_zeta2": max_z,
                "mean_over_log": mean_z / math.log(R),
            }
        )
        print(
            f"{R:8.1f} {l2:14.6e} {windowed:14.6e} {mean_z:14.6e} "
            f"{max_z:14.6e} {mean_z/math.log(R):12.4f}"
        )

    # fit mean |zeta|^2 ~ C * R^beta
    Rs = np.array([r["R"] for r in rows], dtype=np.float64)
    means = np.array([r["mean_zeta2"] for r in rows], dtype=np.float64)
    slope, intercept = np.polyfit(np.log(Rs), np.log(means), 1)
    pred = intercept + slope * np.log(Rs)
    rms = float(np.sqrt(np.mean((np.log(means) - pred) ** 2)))
    print("\nPower fit: mean_{[R,2R]} |zeta(1/2+it)|^2 ~ C * R^beta")
    print(f"  beta = {slope:.6f}")
    print(f"  C = {math.exp(intercept):.6e}")
    print(f"  rms residual in log = {rms:.6e}")

    # logarithmic fit: mean ~ a + c log R
    coef = np.polyfit(np.log(Rs), means, 1)
    pred_log = coef[1] + coef[0] * np.log(Rs)
    rms_log = float(np.sqrt(np.mean((means - pred_log) ** 2)))
    print("Log fit: mean ~ a + c log R")
    print(f"  c = {coef[0]:.6f}")
    print(f"  a = {coef[1]:.6f}")
    print(f"  rms residual = {rms_log:.6e}")

    # relative residuals
    print("\nRelative comparison:")
    for r in rows:
        print(
            f"  R={r['R']:.0f}  mean={r['mean_zeta2']:.6f}  "
            f"log(R)={math.log(r['R']):.6f}  mean/log(R)={r['mean_over_log']:.4f}"
        )

    print("\nExploratory statement:")
    if abs(slope) < 0.15 and rms_log < rms * max(means):
        print(
            "  On these four windows the average of |zeta|^2 grows much more slowly"
            " than a positive power of R and is closer to a logarithmic trend."
        )
    else:
        print(
            "  The fitted power beta and the logarithmic residual are reported above;"
            " four windows cannot decide an asymptotic bound."
        )
    print(
        "  A logarithmic average is compatible with the classical unconditional mean-square"
        " law and does not decide the pointwise F-Gap claim."
    )
    print("  This probe does not prove RH and does not disprove RH.")

    out = os.path.join(HERE, "task6_probe.txt")
    with open(out, "w") as f:
        f.write(f"beta={slope:.8f}\nrms_power={rms:.8e}\nrms_log={rms_log:.8e}\n")
        for r in rows:
            f.write(
                f"R={r['R']} l2={r['l2_mass']:.8e} windowed={r['windowed_l2']:.8e} "
                f"mean={r['mean_zeta2']:.8e} max={r['max_zeta2']:.8e}\n"
            )
    print(f"Wrote {out}")


if __name__ == "__main__":
    main()
