# Detail energies and a prime-pair multiplicativity check

This note records finite numerical diagnostics only. It does not prove or disprove the Riemann hypothesis.

The earlier `rh_probe.py` run that was supposed to emit `W(u)` and `b_vec` had not produced those artifacts in this checkout, so `rh-probe/rh_probe.py` builds them here and `rh-probe/detail_energies.py` consumes them.

## Definitions

- `psi_0(x) = floor(1/x) - 1/x`
- `psi_k(x) = psi_0(x/k)`
- `W(u) = (1/pi) int_0^inf cos(u t) |zeta(1/2+it)|^2 / (1/4+t^2) dt`
- `b_k = k (log k + gamma - H_k)`
- `G_{km} = sqrt(k m) W(log(k/m))`
- `delta_N^2 = 1 - b_N^T G_N^{-1} b_N`, with `delta_0^2 = 1`
- Detail energy from Gram-Schmidt of `psi_1, ..., psi_N` against `1_{(0,1)}`:
  `e_N = delta_{N-1}^2 - delta_N^2 = <1, phi_N>^2`

The pasted sketch used `(1 - prev_delta2) - delta2` for `N > 1`. That expression is not the Gram-Schmidt increment. The computation uses `e_N = prev_delta2 - delta2`.

`W` was tabulated at every needed `|log(k/m)|` for `N_max = 80`, with `T = 4000` and `dt = 0.02`. Linear algebra used `numpy.linalg.solve`, with `pinv` only as a check.

## Input checks

- Series value: `W(0) = 1.260661401508`
- Zeta integral at `T = 4000`: `W(0) = 1.2605831926`, absolute error `7.821e-5`, relative error `6.204e-5`
- `b_1 = gamma - 1 = -0.42278433509846713`
- Real-space check of `W(log k)` against `<psi_1, psi_k>/sqrt(k)`:

| k | W from zeta | real-space | absolute error |
|---:|---:|---:|---:|
| 2 | 1.09162463 | 1.09201724 | 3.926e-4 |
| 3 | 0.99559141 | 0.99589523 | 3.038e-4 |
| 5 | 0.87736106 | 0.87757967 | 2.186e-4 |

A coarser sensitivity run at `T = 8000`, `dt = 0.02` moved the `(p,q) = (2,2)` relative error only from `0.848` to `0.847`. The early-pair conclusion below is stable under that change of cutoff.

Gram-Schmidt cross-check on `N = 1..40`: max `|e_delta - e_GS| = 2.11e-16`.

No Gram matrix had `cond(G_N) > 1e6`. The largest condition number was `cond(G_80) = 2.322e4`. Every `e_N` stayed nonnegative.

## Residuals and detail energies

`delta_N^2` stays near `0.846` through `N = 80`, matching the earlier click-atom Gram probe. The captured energy `sum_{N=1}^{80} e_N = 1 - delta_80^2 = 0.15401772`.

| N | delta_N^2 | e_N | cond(G_N) |
|---:|---:|---:|---:|
| 1 | 8.58203255e-01 | 1.41796745e-01 | 1.000e+00 |
| 2 | 8.52776848e-01 | 5.42640691e-03 | 1.593e+01 |
| 3 | 8.49513172e-01 | 3.26367530e-03 | 3.105e+01 |
| 4 | 8.48143802e-01 | 1.36937030e-03 | 5.937e+01 |
| 5 | 8.47196054e-01 | 9.47748458e-04 | 8.793e+01 |
| 6 | 8.46920580e-01 | 2.75473774e-04 | 1.279e+02 |
| 10 | 8.46270698e-01 | 4.32510302e-05 | 3.399e+02 |
| 20 | 8.46036317e-01 | 1.75582894e-08 | 1.371e+03 |
| 40 | 8.45995479e-01 | 1.78810146e-06 | 5.613e+03 |
| 80 | 8.45982277e-01 | 1.43182454e-08 | 2.322e+04 |

## Multiplicativity test

For primes `p <= q` with `p q <= 80`, compare

`e_{p q}` with `e_p e_q / e_1`.

Relative error: `|lhs - rhs| / max(|lhs|, |rhs|)`.

There are 26 such pairs.

| statistic | all pairs | p = q | p != q |
|---|---:|---:|---:|
| n | 26 | 4 | 22 |
| min | 5.884e-02 | 2.391e-01 | 5.884e-02 |
| q25 | 5.530e-01 | 6.865e-01 | 5.530e-01 |
| median | 8.478e-01 | 8.420e-01 | 8.623e-01 |
| q75 | 9.452e-01 | 8.718e-01 | 9.517e-01 |
| max | 9.975e-01 | 9.422e-01 | 9.975e-01 |
| mean | 7.145e-01 | 7.163e-01 | 7.142e-01 |

Bin counts for all 26 pairs:

| relative error | count |
|---|---:|
| `< 1e-6` | 0 |
| `[1e-6, 1e-3)` | 0 |
| `[1e-3, 1e-1)` | 1 |
| `[1e-1, 1)` | 25 |
| `>= 1` | 0 |

The single pair under `1e-1` is `(p,q) = (2,11)`, relative error `5.884e-2`. Every other pair is at least `1.14e-1`.

Early pairs, where the energies are well above the `W` error:

| p | q | pq | e_{pq} | e_p e_q / e_1 | relative error |
|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 4 | 1.3694e-03 | 2.0766e-04 | 8.484e-01 |
| 2 | 3 | 6 | 2.7547e-04 | 1.2490e-04 | 5.466e-01 |
| 2 | 5 | 10 | 4.3251e-05 | 3.6269e-05 | 1.614e-01 |
| 3 | 3 | 9 | 9.8723e-05 | 7.5119e-05 | 2.391e-01 |
| 3 | 5 | 15 | 5.7224e-06 | 2.1814e-05 | 7.377e-01 |

The product rule `e_{pq} = e_p e_q / e_1` does not hold on this range. The typical relative error is about `0.85`.

## What these numbers cannot decide

- The asymptotic size of `e_N` or `delta_N^2`
- Whether a weaker approximate multiplicativity appears at much larger `N`
- The truth of RH

## Reproduce

```bash
python3 rh-probe/rh_probe.py --N-max 80
python3 rh-probe/detail_energies.py --N-max 80 --artifacts rh-probe/artifacts.npz
```
