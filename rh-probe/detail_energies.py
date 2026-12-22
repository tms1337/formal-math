#!/usr/bin/env python3
"""
Numerical diagnostic for detail / Gram–Schmidt energies (RH probe).
This script does not prove or disprove the Riemann Hypothesis.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

import numpy as np

_SCRIPT_DIR = Path(__file__).resolve().parent
if str(_SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPT_DIR))

try:
    from rh_probe import build_G, b_vec, compute_Wdict, load_artifacts
except ImportError:
    build_G = None  # type: ignore[misc, assignment]
    b_vec = None  # type: ignore[misc, assignment]
    compute_Wdict = None  # type: ignore[misc, assignment]
    load_artifacts = None  # type: ignore[misc, assignment]

COND_FLAG_THRESHOLD = 1e6
NEG_ENERGY_TOLERANCE = 1e-10
DELTA2_MIN = -1e-8
DELTA2_MAX = 1.0 + 1e-8
GS_CHECK_N_MAX = 40
DEFAULT_ARTIFACTS = _SCRIPT_DIR / "artifacts.npz"
RESULTS_PATH = _SCRIPT_DIR / "detail_energy_results.json"


def _require_rh_probe() -> None:
    if build_G is None or b_vec is None:
        raise ImportError(
            "rh_probe is not available; run from rh-probe/ once rh_probe.py exists."
        )


def detail_energies(N_max: int, Wdict: dict) -> dict[str, Any]:
    """
    Compute detail energies e_N, residual variances delta_N^2, and condition numbers.

    e_N = delta_{N-1}^2 - delta_N^2 with delta_0^2 := 1.
    """
    _require_rh_probe()

    e = np.zeros(N_max, dtype=np.float64)
    delta2 = np.zeros(N_max, dtype=np.float64)
    cond = np.zeros(N_max, dtype=np.float64)
    flags: list[str] = []

    prev_delta2 = 1.0
    gs_energies: list[float] = []
    gs_check_limit = min(N_max, GS_CHECK_N_MAX)

    for N in range(1, N_max + 1):
        G = build_G(N, Wdict)
        b = np.asarray(b_vec(N), dtype=np.float64).reshape(-1)

        c = np.linalg.cond(G)
        cond[N - 1] = c

        if c > COND_FLAG_THRESHOLD:
            flags.append(f"N={N}: cond(G)={c:.4e} > {COND_FLAG_THRESHOLD:.0e}")

        used_pinv = False
        a: np.ndarray | None = None

        if not np.all(np.isfinite(G)) or not np.all(np.isfinite(b)):
            flags.append(f"N={N}: non-finite G or b")
            used_pinv = True
        else:
            try:
                a = np.linalg.solve(G, b)
                d2_try = float(1.0 - b @ a)
                if (
                    not np.all(np.isfinite(a))
                    or not np.isfinite(d2_try)
                    or d2_try < DELTA2_MIN
                    or d2_try > DELTA2_MAX
                ):
                    flags.append(
                        f"N={N}: solve(G,b) unusable (finite={np.all(np.isfinite(a))}, "
                        f"delta2={d2_try})"
                    )
                    used_pinv = True
            except np.linalg.LinAlgError:
                flags.append(f"N={N}: solve(G,b) failed")
                used_pinv = True

        if used_pinv:
            a = np.linalg.pinv(G) @ b
            flags.append(f"N={N}: used pinv for projection coefficients")

        a_pinv = np.linalg.pinv(G) @ b
        d2 = float(1.0 - b @ a)
        d2_pinv = float(1.0 - b @ a_pinv)
        if abs(d2 - d2_pinv) > 1e-8 * max(1.0, abs(d2), abs(d2_pinv)):
            flags.append(
                f"N={N}: |delta2_solve - delta2_pinv|={abs(d2 - d2_pinv):.4e}"
            )

        delta2[N - 1] = d2
        e_N = prev_delta2 - d2
        e[N - 1] = e_N
        prev_delta2 = d2

        if not np.isfinite(e_N):
            flags.append(f"N={N}: non-finite detail energy e_N={e_N}")
        elif e_N < -NEG_ENERGY_TOLERANCE:
            flags.append(f"N={N}: negative detail energy e_N={e_N:.6e}")

        if N <= gs_check_limit:
            gs_e = _gram_schmidt_energy_N(G, b)
            gs_energies.append(gs_e)
            if np.isfinite(gs_e) and np.isfinite(e_N):
                if abs(e_N - gs_e) > 1e-6 * max(1.0, abs(e_N), abs(gs_e)):
                    flags.append(
                        f"N={N}: |e_delta - e_GS|={abs(e_N - gs_e):.4e}"
                    )

    out: dict[str, Any] = {
        "e": e,
        "delta2": delta2,
        "cond": cond,
        "flags": flags,
    }

    if gs_energies:
        diffs = [
            abs(e[i] - gs_energies[i])
            for i in range(len(gs_energies))
            if np.isfinite(e[i]) and np.isfinite(gs_energies[i])
        ]
        out["max_abs_e_delta_minus_e_GS"] = float(max(diffs)) if diffs else float("nan")

    return out


def _gram_schmidt_energy_N(G: np.ndarray, b: np.ndarray) -> float:
    """e_N = <1, phi_N>^2 via modified Gram–Schmidt in coefficient space (G-inner product)."""
    N = G.shape[0]
    Gn = np.asarray(G, dtype=np.float64)
    bn = np.asarray(b, dtype=np.float64).reshape(-1)
    phis: list[np.ndarray] = []

    for j in range(N):
        u = np.zeros(N, dtype=np.float64)
        u[j] = 1.0
        for phi in phis:
            coeff = float(u @ Gn @ phi)
            u = u - coeff * phi
        norm_sq = float(u @ Gn @ u)
        if norm_sq <= 0.0 or not np.isfinite(norm_sq):
            return float("nan")
        u = u / np.sqrt(norm_sq)
        phis.append(u)
        if j == N - 1:
            return float((u @ bn) ** 2)

    return float("nan")


def primes_upto(n: int) -> list[int]:
    """Eratosthenes sieve: all primes <= n."""
    if n < 2:
        return []
    is_prime = bytearray(b"\x01") * (n + 1)
    is_prime[0] = 0
    is_prime[1] = 0
    p = 2
    while p * p <= n:
        if is_prime[p]:
            step = p
            start = p * p
            is_prime[start : n + 1 : step] = b"\x00" * ((n - start) // step + 1)
        p += 1
    return [i for i in range(2, n + 1) if is_prime[i]]


def _multiplicativity_record(e: np.ndarray, p: int, q: int) -> dict[str, Any]:
    pq = p * q
    lhs = float(e[pq - 1])
    denom = float(e[0])
    if abs(denom) < 1e-30:
        rhs = float("inf") if lhs != 0 else float("nan")
    else:
        rhs = float(e[p - 1] * e[q - 1] / denom)
    abs_err = abs(lhs - rhs)
    rel_err = abs_err / max(abs(lhs), abs(rhs), 1e-30)
    return {
        "p": p,
        "q": q,
        "pq": pq,
        "lhs": lhs,
        "rhs": rhs,
        "abs_err": abs_err,
        "rel_err": rel_err,
    }


def test_multiplicativity(e: np.ndarray, N_max: int) -> list[dict[str, Any]]:
    """
    Compare e_{pq} with e_p e_q / e_1 for primes p <= q, p*q <= N_max.

    Mathematical index e_N is stored at e[N-1].
    """
    primes = primes_upto(N_max)
    records: list[dict[str, Any]] = []
    for i, p in enumerate(primes):
        for q in primes[i:]:
            if p * q <= N_max:
                records.append(_multiplicativity_record(e, p, q))
    return records


def test_multiplicativity_all_pairs(e: np.ndarray, N_max: int) -> list[dict[str, Any]]:
    """All (p, q) with p, q prime and p*q <= N_max (both orderings when p != q)."""
    primes = primes_upto(N_max)
    records: list[dict[str, Any]] = []
    for p in primes:
        for q in primes:
            if p * q <= N_max:
                records.append(_multiplicativity_record(e, p, q))
    return records


def summarize_rel_errors(records: list[dict[str, Any]]) -> dict[str, Any]:
    """Distribution of rel_err; overall and split by p==q vs p!=q."""

    def _summarize(sub: list[dict[str, Any]]) -> dict[str, Any]:
        if not sub:
            return {
                "n": 0,
                "min": None,
                "q25": None,
                "median": None,
                "q75": None,
                "max": None,
                "mean": None,
                "bins": {
                    "<1e-6": 0,
                    "[1e-6,1e-3)": 0,
                    "[1e-3,1e-1)": 0,
                    "[1e-1,1)": 0,
                    ">=1": 0,
                },
            }
        rel = np.array([r["rel_err"] for r in sub], dtype=np.float64)
        bins = {
            "<1e-6": int(np.sum(rel < 1e-6)),
            "[1e-6,1e-3)": int(np.sum((rel >= 1e-6) & (rel < 1e-3))),
            "[1e-3,1e-1)": int(np.sum((rel >= 1e-3) & (rel < 1e-1))),
            "[1e-1,1)": int(np.sum((rel >= 1e-1) & (rel < 1.0))),
            ">=1": int(np.sum(rel >= 1.0)),
        }
        return {
            "n": int(rel.size),
            "min": float(np.min(rel)),
            "q25": float(np.percentile(rel, 25)),
            "median": float(np.median(rel)),
            "q75": float(np.percentile(rel, 75)),
            "max": float(np.max(rel)),
            "mean": float(np.mean(rel)),
            "bins": bins,
        }

    eq = [r for r in records if r["p"] == r["q"]]
    ne = [r for r in records if r["p"] != r["q"]]
    return {
        "all": _summarize(records),
        "p_eq_q": _summarize(eq),
        "p_ne_q": _summarize(ne),
    }


def _print_energy_table(
    N_max: int, delta2: np.ndarray, e: np.ndarray, cond: np.ndarray
) -> None:
    print("\nDetail energies (delta_N^2, e_N, cond(G_N)):")
    print(f"{'N':>4}  {'delta_N^2':>14}  {'e_N':>14}  {'cond(G)':>12}")
    indices = list(range(1, min(20, N_max) + 1))
    for k in range(30, N_max + 1, 10):
        if k not in indices:
            indices.append(k)
    for N in sorted(set(indices)):
        i = N - 1
        flag = " !" if cond[i] > COND_FLAG_THRESHOLD else ""
        print(
            f"{N:4d}  {delta2[i]:14.8e}  {e[i]:14.8e}  {cond[i]:12.4e}{flag}"
        )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Detail-energy diagnostic for rh-probe (numerical only)."
    )
    parser.add_argument(
        "--N-max",
        type=int,
        default=80,
        dest="N_max",
        help="Maximum N for incremental Gram matrices (default: 80)",
    )
    parser.add_argument(
        "--artifacts",
        type=str,
        default=None,
        help="Optional path to precomputed artifacts for Wdict",
    )
    args = parser.parse_args(argv)

    _require_rh_probe()

    art_path = (
        Path(args.artifacts)
        if args.artifacts is not None
        else DEFAULT_ARTIFACTS
    )

    Wdict: dict
    if art_path.exists():
        _art_N_max, Wdict, _b_art = load_artifacts(art_path)
    else:
        print(
            f"Artifacts not found at {art_path}; computing Wdict(N_max={args.N_max}).",
            file=sys.stderr,
        )
        Wdict = compute_Wdict(args.N_max)

    result = detail_energies(args.N_max, Wdict)
    e = result["e"]
    delta2 = result["delta2"]
    cond = result["cond"]
    flags = result["flags"]

    if "max_abs_e_delta_minus_e_GS" in result:
        print(
            f"\nGS cross-check (N=1..{min(args.N_max, GS_CHECK_N_MAX)}): "
            f"max |e_delta - e_GS| = {result['max_abs_e_delta_minus_e_GS']:.6e}"
        )

    _print_energy_table(args.N_max, delta2, e, cond)

    if flags:
        print("\nFlags:")
        for fl in flags:
            print(f"  - {fl}")

    records = test_multiplicativity(e, args.N_max)
    records_all = test_multiplicativity_all_pairs(e, args.N_max)
    summaries = {
        "unordered_p_le_q": summarize_rel_errors(records),
        "all_ordered_pairs": summarize_rel_errors(records_all),
    }

    print("\nMultiplicativity rel_err summary (unordered p<=q):")
    s = summaries["unordered_p_le_q"]["all"]
    print(f"  n={s['n']}  median={s['median']:.4e}  max={s['max']:.4e}")
    print(f"  bins: {s['bins']}")

    worst = sorted(records, key=lambda r: r["rel_err"], reverse=True)[:10]
    print("\n10 worst pairs by rel_err (p<=q):")
    print(f"{'p':>4} {'q':>4} {'pq':>5}  {'rel_err':>12}  {'lhs':>12}  {'rhs':>12}")
    for r in worst:
        print(
            f"{r['p']:4d} {r['q']:4d} {r['pq']:5d}  "
            f"{r['rel_err']:12.4e}  {r['lhs']:12.4e}  {r['rhs']:12.4e}"
        )

    bad_cond = [
        {"N": n + 1, "cond": float(cond[n])}
        for n in range(args.N_max)
        if cond[n] > COND_FLAG_THRESHOLD
    ]
    if bad_cond:
        print(f"\nWARNING: cond(G) > {COND_FLAG_THRESHOLD:.0e} at N:", end=" ")
        print(", ".join(str(x["N"]) for x in bad_cond))

    payload = {
        "N_max": args.N_max,
        "e": e.tolist(),
        "delta2": delta2.tolist(),
        "cond": cond.tolist(),
        "flags": flags,
        "records": records,
        "records_all_ordered_pairs": records_all,
        "summaries": summaries,
        "cond_G_above_threshold": bad_cond,
    }
    if "max_abs_e_delta_minus_e_GS" in result:
        payload["max_abs_e_delta_minus_e_GS"] = result["max_abs_e_delta_minus_e_GS"]

    RESULTS_PATH.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"\nWrote {RESULTS_PATH}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())