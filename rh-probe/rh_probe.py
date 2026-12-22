#!/usr/bin/env python3
"""
Numerical diagnostic for W(u) and Gram-style matrix G (not an RH proof).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import time
from concurrent import futures
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy import integrate

# Euler–Mascheroni constant.
GAMMA = float(mp.euler)

# Wdict keys: round(u, 12) for stable lookup from build_G (lookup_W).
W_KEY_DECIMALS = 12

CACHE_DIR = Path("/tmp/rh_probe_cache")
W0_REFERENCE = 1.2606614015
ZETA_TAB_DPS = 15
U_BLOCK_SIZE = 128


def b_k(k: int) -> float:
    if k < 1:
        raise ValueError("k must be >= 1")
    h_k = sum(1.0 / j for j in range(1, k + 1))
    return k * (np.log(k) + GAMMA - h_k)


def b_vec(N: int) -> np.ndarray:
    return np.array([b_k(k) for k in range(1, N + 1)], dtype=float)


def needed_u(N_max: int) -> np.ndarray:
    """Sorted unique nonnegative |log(k/m)| for 1 <= k, m <= N_max."""
    vals = {0.0}
    for k in range(1, N_max + 1):
        for m in range(1, N_max + 1):
            vals.add(abs(np.log(k / m)))
    return np.array(sorted(vals), dtype=float)


def _cache_tag(T: float, dt: float) -> str:
    payload = f"T={T:g},dt={dt:g},dps={ZETA_TAB_DPS},fp"
    return hashlib.sha256(payload.encode()).hexdigest()[:16]


def _zeta_half_sq_fp() -> float:
    z = mp.fp.zeta(0.5)
    return float(z.real * z.real + z.imag * z.imag)


def _siegelz_sq_at_index(i: int, dt: float) -> float:
    if i == 0:
        return _zeta_half_sq_fp()
    t = i * dt
    z = mp.fp.siegelz(t)
    return float(z * z)


def _zeta_sq_worker(args: tuple[int, int, float]) -> tuple[int, int, np.ndarray]:
    i0, i1, dt = args
    mp.mp.dps = ZETA_TAB_DPS
    out = np.empty(i1 - i0, dtype=np.float64)
    for j, i in enumerate(range(i0, i1)):
        out[j] = _siegelz_sq_at_index(i, dt)
    return i0, i1, out


def _tabulate_zeta_sq(T: float, dt: float, max_workers: int = 4) -> tuple[np.ndarray, np.ndarray]:
    """Tabulate |zeta(1/2+it)|^2 on [0, T]; cache under /tmp/rh_probe_cache."""
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    tag = _cache_tag(T, dt)
    t_path = CACHE_DIR / f"t_{tag}.npy"
    z_path = CACHE_DIR / f"zeta_sq_{tag}.npy"

    if t_path.is_file() and z_path.is_file():
        return np.load(t_path), np.load(z_path)

    n = int(round(T / dt))
    t_grid = np.linspace(0.0, T, n + 1, dtype=np.float64)
    np.save(t_path, t_grid)

    zeta_sq = np.lib.format.open_memmap(
        z_path, mode="w+", dtype=np.float64, shape=t_grid.shape
    )

    mp.mp.dps = ZETA_TAB_DPS
    chunk = max(1, (len(t_grid) + max_workers - 1) // max_workers)
    tasks = []
    for i0 in range(0, len(t_grid), chunk):
        i1 = min(len(t_grid), i0 + chunk)
        tasks.append((i0, i1, dt))

    with futures.ProcessPoolExecutor(max_workers=max_workers) as ex:
        for i0, i1, part in ex.map(_zeta_sq_worker, tasks):
            zeta_sq[i0:i1] = part
            zeta_sq.flush()

    zeta_sq = np.array(np.load(z_path), dtype=np.float64)
    return t_grid, zeta_sq


def _mean_square_zeta_sq(t: np.ndarray | float) -> np.ndarray:
    t = np.asarray(t, dtype=np.float64)
    return np.log(np.maximum(t, 2.0 * np.pi) / (2.0 * np.pi)) + 2.0 * GAMMA - 1.0


_TAIL_ZERO_CACHE: dict[float, float] = {}


def _tail_integral_zero(T: float) -> float:
    """(1/pi) int_T^inf m(t)/(1/4+t^2) dt for mean-square model m."""
    if T in _TAIL_ZERO_CACHE:
        return _TAIL_ZERO_CACHE[T]

    def integrand(t: float) -> float:
        return float(_mean_square_zeta_sq(t) / (0.25 + t * t))

    val, _ = integrate.quad(integrand, T, np.inf, limit=150)
    out = val / np.pi
    _TAIL_ZERO_CACHE[T] = out
    return out


def _tail_vectorized(u: np.ndarray, T: float) -> np.ndarray:
    """
    Vectorized tail estimate for all u (no per-u quad).

    u = 0: analytic-style tail from the mean-square model (one global quad).
    u > 0: boundary term from integration-by-parts on cos(u t)/(1/4+t^2),
    which decays as O(1/(u T^2)) and is negligible at T=4000 for moderate u.
    """
    u = np.asarray(u, dtype=np.float64)
    tail = np.zeros_like(u)
    tail0 = _tail_integral_zero(T)

    small = np.abs(u) < 1e-14
    tail[small] = tail0

    large = ~small
    if np.any(large):
        mT = float(_mean_square_zeta_sq(np.array([T]))[0])
        denom = 0.25 + T * T
        # Leading IBP boundary term: -(1/pi) sin(uT) m(T) / (u (1/4+T^2)).
        tail[large] = -np.sin(u[large] * T) * mT / (np.pi * u[large] * denom)
    return tail


def W0_reference_series() -> float:
    """
    W(0) = 1 + sum_{n>=1} [1 - 2 n log(1+1/n) + n/(n+1)]
    evaluated to ~1e-9 via mpmath (series + zeta-function tail).
    """
    mp.mp.dps = 40

    def term(n: mp.mpf) -> mp.mpf:
        return 1 - 2 * n * mp.log(1 + 1 / n) + n / (n + 1)

    return float(1 + mp.nsum(lambda n: term(mp.mpf(n)), [1, mp.inf]))


def _trapezoid_weights(n: int, dt: float) -> np.ndarray:
    w = np.full(n, dt, dtype=np.float64)
    w[0] *= 0.5
    w[-1] *= 0.5
    return w


def _vectorized_W(u_vals: np.ndarray, t_grid: np.ndarray, zeta_sq: np.ndarray, T: float, dt: float) -> np.ndarray:
    w = _trapezoid_weights(len(t_grid), dt)
    kernel = w * zeta_sq / (0.25 + t_grid * t_grid)
    u_vals = np.asarray(u_vals, dtype=np.float64)
    W = np.empty(len(u_vals), dtype=np.float64)
    for i0 in range(0, len(u_vals), U_BLOCK_SIZE):
        u_block = u_vals[i0 : i0 + U_BLOCK_SIZE]
        cos_mat = np.cos(np.outer(u_block, t_grid))
        W[i0 : i0 + len(u_block)] = (cos_mat @ kernel) / np.pi
    W += _tail_vectorized(u_vals, T)
    return W


def compute_Wdict(
    N_max: int,
    T: float = 4000.0,
    dt: float = 0.02,
    max_workers: int = 4,
) -> dict[float, float]:
    u_vals = needed_u(N_max)
    t_grid, zeta_sq = _tabulate_zeta_sq(T, dt, max_workers=max_workers)
    W = _vectorized_W(u_vals, t_grid, zeta_sq, T, dt)
    wdict: dict[float, float] = {}
    for u, w in zip(u_vals, W):
        wdict[round(float(u), W_KEY_DECIMALS)] = float(w)
    return wdict


def lookup_W(Wdict: dict[float, float], u: float) -> float:
    """Lookup W(u) by round(u, 12)."""
    key = round(float(u), W_KEY_DECIMALS)
    if key in Wdict:
        return Wdict[key]
    for dk in (0.0, 1e-12, -1e-12):
        k2 = round(key + dk, W_KEY_DECIMALS)
        if k2 in Wdict:
            return Wdict[k2]
    raise KeyError(f"W({u}) not in Wdict (key {key})")


def build_G(N: int, Wdict: dict[float, float]) -> np.ndarray:
    G = np.zeros((N, N), dtype=float)
    for k in range(1, N + 1):
        for m in range(1, N + 1):
            u = abs(np.log(k / m))
            G[k - 1, m - 1] = np.sqrt(k * m) * lookup_W(Wdict, u)
    return G


def inner_psi1_psik(k: int, n_break: int = 4000) -> float:
    """
    <psi_1, psi_k> = int_0^inf psi_0(x) psi_0(x/k) dx with psi_0(x)=floor(1/x)-1/x.
    Piecewise scipy integration on breakpoints 1/n and k/m (smooth on each piece).
    """
    if k < 1:
        raise ValueError("k >= 1")

    def psi0(x: float) -> float:
        if x <= 0.0:
            return 0.0
        return np.floor(1.0 / x) - 1.0 / x

    def psi_kx(x: float) -> float:
        return np.floor(k / x) - k / x

    def integrand(x: float) -> float:
        return psi0(x) * psi_kx(x)

    pts = sorted(
        {1.0 / n for n in range(1, n_break + 1)}
        | {k / m for m in range(1, n_break + 1)}
        | {1.0, float(k)}
    )
    total = 0.0
    for i in range(len(pts) - 1):
        a, b = pts[i], pts[i + 1]
        if b <= a:
            continue
        total += integrate.quad(integrand, a, b, limit=40)[0]
    x_tail = max(1.0, float(k))
    total += k / x_tail
    return total


def realspace_sanity_check(Wdict: dict[float, float], ks: tuple[int, ...] = (2, 3, 5)) -> list[str]:
    """Compare W(log k) to <psi_1, psi_k>/sqrt(k)."""
    flags: list[str] = []
    for k in ks:
        u = np.log(float(k))
        w = lookup_W(Wdict, u)
        ip = inner_psi1_psik(k)
        ref = ip / np.sqrt(k)
        err = abs(w - ref)
        print(f"  real-space k={k}: W(log k)={w:.8f}, <psi1,psik>/sqrt(k)={ref:.8f}, |err|={err:.3e}")
        if err > 1e-3:
            flags.append(f"k={k}: real-space |err|={err:.3e} > 1e-3")
            print("  FLAG: real-space mismatch > 1e-3")
    return flags


def save_artifacts(path: str | Path, N_max: int, Wdict: dict[float, float], b: np.ndarray) -> None:
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    keys = np.array(sorted(Wdict.keys()), dtype=float)
    vals = np.array([Wdict[k] for k in keys], dtype=float)
    np.savez_compressed(
        path,
        N_max=np.int64(N_max),
        W_keys=keys,
        W_vals=vals,
        b=b,
        key_decimals=np.int64(W_KEY_DECIMALS),
        meta=json.dumps({"key_convention": f"round(u, {W_KEY_DECIMALS})"}),
    )


def load_artifacts(path: str | Path) -> tuple[int, dict[float, float], np.ndarray]:
    path = Path(path)
    data = np.load(path, allow_pickle=False)
    N_max = int(data["N_max"])
    keys = data["W_keys"]
    vals = data["W_vals"]
    b = data["b"]
    Wdict = {round(float(kk), W_KEY_DECIMALS): float(v) for kk, v in zip(keys, vals)}
    return N_max, Wdict, b


def main() -> None:
    parser = argparse.ArgumentParser(description="RH-probe W(u) and b-vector diagnostic")
    parser.add_argument("--N-max", type=int, default=80, dest="N_max")
    parser.add_argument("--T", type=float, default=4000.0)
    parser.add_argument("--dt", type=float, default=0.02)
    parser.add_argument(
        "--out",
        type=str,
        default=str(Path(__file__).resolve().parent / "artifacts.npz"),
    )
    args = parser.parse_args()

    t_start = time.perf_counter()

    b1 = b_k(1)
    if abs(b1 - (GAMMA - 1.0)) > 1e-12:
        raise AssertionError(f"b_1={b1} != gamma-1={GAMMA - 1}")

    w0_ref = W0_reference_series()
    print(f"W(0) reference series: {w0_ref:.12f} (tabulated {W0_REFERENCE})")

    print(f"Building Wdict for N_max={args.N_max}, T={args.T}, dt={args.dt} ...")
    t0 = time.perf_counter()
    Wdict = compute_Wdict(args.N_max, T=args.T, dt=args.dt)
    print(f"  Wdict built in {time.perf_counter() - t0:.1f}s ({len(Wdict)} rounded u keys)")

    w0_zeta = lookup_W(Wdict, 0.0)
    err0 = abs(w0_zeta - w0_ref)
    print(f"W(0) from zeta integral: {w0_zeta:.10f}, |error|={err0:.6e}")
    if err0 > 1e-3:
        print("FLAG: W(0) mismatch > 1e-3")
    if err0 >= 1e-2:
        raise RuntimeError(f"W(0) error {err0} >= 1e-2; aborting")

    print("Real-space sanity (W(log k) vs <psi_1, psi_k>/sqrt(k)):")
    realspace_sanity_check(Wdict)

    N_cs = min(2, args.N_max)
    if N_cs >= 2:
        G2 = build_G(N_cs, Wdict)
        g11, g22, g12 = G2[0, 0], G2[1, 1], G2[0, 1]
        cs_bound = np.sqrt(g11 * g22)
        if abs(g12) > cs_bound * (1.0 + 1e-9) + 1e-10:
            print(f"FLAG: Cauchy-Schwarz |G_12|={abs(g12)} > sqrt(G_11 G_22)={cs_bound}")

    b = b_vec(args.N_max)
    out_path = Path(args.out)
    save_artifacts(out_path, args.N_max, Wdict, b)
    elapsed = time.perf_counter() - t_start
    print(f"Saved artifacts to {out_path}")
    print(f"Total runtime: {elapsed:.1f}s")

    sample_us = [0.0]
    if args.N_max >= 2:
        sample_us.append(abs(np.log(2.0)))
    if args.N_max >= 3:
        sample_us.append(abs(np.log(3.0)))
    for u in sample_us:
        print(f"  W({u:.6f}) = {lookup_W(Wdict, u):.8f}")


if __name__ == "__main__":
    main()