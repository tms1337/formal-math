# Numerical probe of the click-atom kernel

This note records finite numerical diagnostics only. It does not prove or disprove the Riemann hypothesis.

Definitions used, without change:

- `psi_0(x) = -frac(1/x) = floor(1/x) - 1/x`
- `psi_k(x) = psi_0(x/k)`
- `W(u) = (1/(2 pi)) int |zeta(1/2+it)|^2 / (1/4+t^2) exp(-i u t) dt`
- `delta_N^2 = 1 - b^T G^{-1} b`
- `b_k = k (log k + gamma - H_k)`
- `G_{km} = (k m)^{1/2} W(log(k/m))`

Zeta values on the critical line were computed with mpmath (`siegelz`, with `|zeta(1/2+it)| = |Z(t)|`, spot-checked against `mpmath.zeta`). Linear algebra used NumPy.

The truncated integral at `T = 50, 200, 1000` leaves a resonant tail of order `1/T`, because `|zeta(1/2+it)|^2` contains frequencies `log(n/m)`. The `W` values used for the Gram matrix therefore include an extension to `T = 8000` and a fitted resonance-tail correction. That correction was checked against real-space inner products.

## W(0) and the direct quadrature

Direct quadrature of the sawtooth gives

`int_0^inf psi_0(x)^2 dx = 1.2606614015078126`

with absolute error below `1e-14`, from stable partial sums at several cutoffs. To 8 digits,

**W(0) = 1.26066140**.

The zeta integral, after the `T = 8000` extension and tail correction, gives `1.2606601915`. The absolute difference from the quadrature is `1.210e-6`, relative difference `9.599e-7`. The zeta route therefore confirms `W(0)` to about 6 digits. The 8-digit value above is the quadrature value, which is the Plancherel partner of `W(0)`.

Truncated values without tail correction:

| T | W_T(0) | quadrature − W_T(0) |
|---:|---:|---:|
| 50 | 1.2339441572 | 2.672e-2 |
| 200 | 1.2518052967 | 8.856e-3 |
| 1000 | 1.2583570724 | 2.304e-3 |

Real-space checks of the corrected kernel:

| k | u = log k | W from real space | W from zeta | absolute difference |
|---:|---:|---:|---:|---:|
| 1 | 0 | 1.2606614015 | 1.2606601915 | 1.210e-6 |
| 2 | 0.693147 | 1.0920667382 | 1.0920674555 | 7.172e-7 |
| 3 | 1.098612 | 0.9959336215 | 0.9959333465 | 2.751e-7 |
| 5 | 1.609438 | 0.8776082218 | 0.8776072611 | 9.607e-7 |
| 8 | 2.079442 | 0.7732799787 | 0.7732818063 | 1.828e-6 |
| 10 | 2.302585 | 0.7258437886 | 0.7258415074 | 2.281e-6 |
| 20 | 2.995732 | 0.5892144938 | 0.5892121208 | 2.373e-6 |

`Im W(u) = 0` because the integrand without the exponential is even. The full `u`-table, including the tail correction and an absolute-error estimate, is in the Task 1 output of `rh_wave_probe.py` and in `task1_W.json`.

## Decay of |W(u)|

On the fine grid `u = 1, 1.05, ..., 20`, the log-log fit `|W(u)| ~ C u^{-p}` gives

- slope `d log|W| / d log u = -2.928442`
- fitted exponent **p = 2.928442**
- rms residual in log = `0.855323`

The residual is large, so a single power is a poor description of the whole interval `[1, 20]`. Refits on subintervals:

| interval | fitted p | rms log residual |
|---|---:|---:|
| [1, 20] | 2.928 | 0.855 |
| [4, 20] | 4.375 | 0.445 |
| [8, 20] | 5.787 | 0.199 |
| [10, 20] | 6.406 | 0.127 |

Sample values: `|W(1)| = 9.822e-1`, `|W(10)| = 4.131e-2`, `|W(20)| = 5.053e-4`.

The task quoted an RH-scale reference `p ~ 1 - eps` (slower than 1) and a convexity-scale reference `p ~ 1/2`. The fitted exponents on these finite intervals are larger than both references: `|W(u)|` decays faster than `u^{-1}` and faster than `u^{-1/2}` on the sampled range. Because the log-log residual is not small, and because the fitted exponent depends on the interval, these numbers do not determine the exponent at infinity.

## Task 2: delta_N^2 and cond(G_N)

`b_1 = -0.4227843350984671`, equal to `gamma - 1` with absolute difference `0`.

`W` was evaluated at the exact pair values `|log(k/m)|`. For every `N` below, `|log(k/m)| <= log N < 20`, so the number of asymptotic entries is 0. No Gram solve needed ridge regularization. Every `delta_N^2` lies in `[0, 1]`.

| N | delta_N^2 | cond(G_N) | min eigenvalue | interpolated entries | asymptotic entries |
|---:|---:|---:|---:|---:|---:|
| 1 | 8.5821191530e-01 | 1.000000e+00 | 1.2607e+00 | 1 | 0 |
| 2 | 8.5274138593e-01 | 1.596747e+01 | 2.2290e-01 | 4 | 0 |
| 5 | 8.4717041638e-01 | 8.826135e+01 | 1.8802e-01 | 25 | 0 |
| 10 | 8.4625138453e-01 | 3.415581e+02 | 1.7539e-01 | 100 | 0 |
| 20 | 8.4601526059e-01 | 1.380401e+03 | 1.6453e-01 | 400 | 0 |
| 50 | 8.4596698379e-01 | 8.925402e+03 | 1.5410e-01 | 2500 | 0 |
| 100 | 8.4595540589e-01 | 3.716592e+04 | 1.4651e-01 | 10000 | 0 |
| 200 | 8.4594827981e-01 | 1.528634e+05 | 1.4176e-01 | 40000 | 0 |
| 500 | 8.4594070159e-01 | 9.961656e+05 | 1.3555e-01 | 250000 | 0 |

`N = 500` was added so that Task 4 could be compared on its full list. The condition number grows, but the smallest eigenvalue stays near `0.14` through `N = 500`. The checked `W` errors are of order `1e-6`; the table reports `delta_N^2` to 10 digits from the linear solve, and the leading digits are stable under that `W` check.

## Task 3: Haar scales

`g(t) = |zeta(1/2+it)|^2 / (1/4+t^2)` was expanded in Haar wavelets on `[-1000, 1000]`, scales `j = 0..12`. The tail estimate for `|t| > 1000` uses the mean-square model for `|zeta|^2` and gives tail `L^2` mass `1.438e-4`.

| j | L2 norm of scale-j coefficients | max abs coefficient | tail L2 |
|---:|---:|---:|---:|
| 0 | 9.930e-18 | 9.930e-18 | 1.438e-4 |
| 1 | 1.763e-01 | 1.246e-01 | 1.438e-4 |
| 2 | 2.484e-01 | 1.756e-01 | 1.438e-4 |
| 3 | 3.488e-01 | 2.466e-01 | 1.438e-4 |
| 4 | 4.878e-01 | 3.449e-01 | 1.438e-4 |
| 5 | 6.791e-01 | 4.802e-01 | 1.438e-4 |
| 6 | 9.259e-01 | 6.547e-01 | 1.438e-4 |
| 7 | 1.267e+00 | 8.959e-01 | 1.438e-4 |
| 8 | 1.754e+00 | 1.240e+00 | 1.438e-4 |
| 9 | 2.441e+00 | 1.726e+00 | 1.438e-4 |
| 10 | 3.156e+00 | 2.231e+00 | 1.438e-4 |
| 11 | 3.138e+00 | 2.217e+00 | 1.438e-4 |
| 12 | 1.899e+00 | 1.304e+00 | 1.438e-4 |

Scale `j = 0` is essentially zero, as expected: `g` is even and the `j = 0` Haar wavelet on `[-T, T]` is odd.

Fit of scale energy for `j >= 2`: `energy_j ~ C 2^{-beta j}` gives **beta = -0.728**, rms log residual `0.551`. The negative sign means the scale energy grows through most of this range and falls only at the finest scales. The max-coefficient slope is `+0.251` in `j`, rms `0.282`.

The task asked whether this decay is consistent with RH (`|zeta|^2 = O(t^eps)`) or with convexity (`|zeta|^2 = O(t^{1/2+eps})`). On this finite scale range the energy does not decay, so the table does not support either decay reference. The Haar energies measure resolution of `g` on `[-1000, 1000]`; they do not isolate a pointwise exponent of `|zeta|^2`.

## Task 4: Farey cross-check

`Phi_user(N) = 1 + sum_{b<=N} phi(b)` is the count requested in the task. The Farey count in `(0, 1]` is `Phi_FL(N) = sum_{b<=N} phi(b) = Phi_user(N) - 1`. `Q_N` was computed from integer Möbius, Mertens, and gcd values, then accumulated in float64.

The identity `Phi_FL(N)^2 int_0^1 D_N(x)^2 dx = 1/4 + Q_N/12` holds to about `1e-15` at `N = 10, 20, 50`, with `D_N(x) = A(x)/Phi_FL(N) - x`. The same identity does not hold with `Phi_user`.

| N | Phi_user | Phi_FL | Q_N | (1/4+Q_N/12)/Phi_user^2 | (1/4+Q_N/12)/Phi_FL^2 | Task 2 delta_N^2 | abs diff vs user ratio |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 10 | 33 | 32 | 8.4158730159 | 8.735746e-04 | 9.290261e-04 | 8.462514e-01 | 8.454e-01 |
| 20 | 129 | 128 | 29.5815910268 | 1.631592e-04 | 1.657185e-04 | 8.460153e-01 | 8.459e-01 |
| 50 | 775 | 774 | 91.6126669001 | 1.312697e-05 | 1.316092e-05 | 8.459670e-01 | 8.460e-01 |
| 100 | 3045 | 3044 | 187.7964408071 | 1.714804e-06 | 1.715931e-06 | 8.459554e-01 | 8.460e-01 |
| 200 | 12233 | 12232 | 468.2292453737 | 2.624128e-07 | 2.624557e-07 | 8.459483e-01 | 8.459e-01 |
| 500 | 76117 | 76116 | 1141.0226268001 | 1.645470e-08 | 1.645514e-08 | 8.459407e-01 | 8.459e-01 |

**Flag:** the Farey ratio and the Task 2 distance disagree by about `0.846` at every listed `N`. That gap is far larger than the `W`-tail error, which is of order `1e-6` on the checked kernel values. The two quantities are not equal on these data.

## Task 5: fitted alpha

Fit of the Task 2 distances for `N = 20, 50, 100, 200, 500`:

`delta_N^2 ~ C N^{-alpha}`

- **fitted alpha = 0.000026**
- standard error `0.000007`
- **95% CI = [0.000012, 0.000039]**
- rms log residual `1.309e-05`
- `C = 0.846065`

Residuals of `log(delta) - fit` stay between `-1.6e-5` and `1.8e-5`. A fixed `alpha = 3` model leaves residuals of size about `2` to `5` in the log. The sequence is nearly flat: from `N = 20` to `N = 500`, `delta_N^2` changes from `0.846015` to `0.845941`.

The same fit applied to the Farey integral `(1/4+Q_N/12)/Phi_FL(N)^2` gives a different exponent:

- Farey alpha = `2.857`
- 95% CI = `[2.800, 2.914]`
- rms log residual = `0.056`

For that Farey sequence, `N^3` times the integral rises from `1.33` at `N = 20` to `2.06` at `N = 500`, while `N^2` times the integral falls. The residuals change sign and do not show a clean `N^{-3} log^c N` pattern on this range. They are also not a stable `N^{-(3-eps)}` law with one fixed `eps`: the local slope is still moving.

Interpretation. The click-atom distances computed from the given least-squares identity stay near `0.846` and do not follow `N^{-3}` or `N^{-2}`. Their fitted alpha is incompatible with both the RH reference `alpha -> 3` and the convexity reference `alpha -> 2`. The Farey integral is a separate diagnostic; its finite-range exponent `2.86` is closer to 3 than to 2, but the confidence interval excludes both 3 and 2, the residual is not small, and `N^3` times the integral has not settled. The Task 4 equality between that Farey ratio and `delta_N^2` fails by about `0.846`. These finite computations are consistent with neither of the two quoted decay laws for `delta_N^2`, and they do not decide RH.

## Task 6: exploratory localisation probe

This section is exploratory. It does not prove or disprove RH, and it does not decide a pointwise bound.

A smooth window, equal to 1 on `[R, 2R]` with short cosine tapers, was applied to `g`. The table uses the two-sided interval `|t| in [R, 2R]`.

| R | L2 mass of g | windowed L2 mass | mean of \|zeta\|^2 | max of \|zeta\|^2 | mean / log R |
|---:|---:|---:|---:|---:|---:|
| 10 | 3.014e-03 | 3.475e-03 | 2.345650 | 5.478 | 1.019 |
| 50 | 1.321e-04 | 1.342e-04 | 3.594467 | 20.045 | 0.919 |
| 200 | 6.235e-06 | 7.847e-06 | 4.963407 | 57.306 | 0.937 |
| 1000 | 1.389e-07 | 1.527e-07 | 6.617559 | 127.034 | 0.958 |

Power fit of the mean: **beta = 0.225845**, rms log residual `0.0350`.
Log fit: mean `~ 0.0855 + 0.9326 log R`, rms residual `0.105`.

The averages rise slowly. Over these four windows a small power and a logarithmic trend both fit moderately well, and `mean / log R` stays between `0.92` and `1.02`. The data do not show a large positive power such as `beta = 1/2`. They also do not establish a bound of the form `(log R)^c`. A slowly growing average is compatible with the classical mean-square law for `|zeta(1/2+it)|^2`, which is unconditional and does not decide the pointwise F-Gap claim.

## What the numerics cannot decide

- The exact exponent of `|W(u)|`, of the Farey integral, or of `delta_N^2` at infinity.
- Any fixed-`eps` shortfall in those exponents, including a distinction between `N^{-3}`, `N^{-3} log^c N`, and `N^{-(3-eps)}`.
- Whether `delta_N^2` tends to 0.
- The truth of the F-Gap pointwise claim for `|zeta(1/2+it)|`.
- The Riemann hypothesis, in either direction.

## Runtime

Tasks 1–5 finished in `1168.6 s`. Task 6 finished in about `22 s`. Both are inside the 30-minute budget. No cutoff reduction was required. The Haar scale range stayed at `j = 0..12` with `T = 1000`.
