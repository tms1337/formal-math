# Numerical probe of the click-atom dictionary, the kernel W(u), and the Farey quantity

This note records a cold numerical run of `rh_wave_probe.py` (Tasks 1–5) and `rh_fgap_probe.py` (Task 6). The computations evaluate the kernel \(W(u)\), the Gram matrices and \(\delta_N^2\) of the click-atom dictionary, Haar coefficients of \(g\), the Farey quantity \(F_N=(1/4+Q_N/12)/\Phi(N)^2\), decay fits, and a windowed localisation probe of \(|\zeta(1/2+it)|^2\). These are numerical diagnostics, not proofs. With the definitions as given, \(\delta_N^2\) and \(F_N\) are not equal: they differ by about \(8.46\times 10^{-1}\) at every \(N\) tested in Task 4, so the Task 4 cross-validation fails; \(\delta_N^2\) does not decay.

## Reproduction

Commands (caches moved aside first so both scripts recomputed from a cold start):

```
cd rh-wave-probe
pip install -r requirements.txt
mkdir -p /tmp/rh_cache_backup && mv .cache/*.npy /tmp/rh_cache_backup/
PYTHONUNBUFFERED=1 python3 rh_wave_probe.py --task all --procs 4 2>&1 | tee out_wave.txt
python3 rh_fgap_probe.py --procs 4 2>&1 | tee out_fgap.txt
```

The printed tables are kept in `out_wave.txt` and `out_fgap.txt`, and the same numbers in `results_wave.json` and `results_fgap.json`.

Python 3.12.3. Packages: numpy 2.5.5, scipy 1.18.1, mpmath 1.4.1, gmpy2 2.3.2. Machine: 4 cores.

Measured cold wall times from `date -u +%s` stamps around the two processes:

| Script | Measured wall | Printed internal wall |
| --- | --- | --- |
| `rh_wave_probe.py --task all --procs 4` | 471 s | 469.72 s (`out_wave.txt`: Total wall time) |
| `rh_fgap_probe.py --procs 4` | 144 s | 143.61 s (`out_fgap.txt`: Wall-clock time) |
| Total | 615 s | — |

The 30-minute budget is 1800 s. The cold total 615 s is inside that budget. Printed task walls in `out_wave.txt`: Task 1, 8.50 s; Task 2, 358.81 s; Task 3, 0.45 s; Task 4, 2.66 s; Task 5, 0.00 s. No separate warm-run wall times were printed on this cold run. Caches are written to `.cache/` (`zeta_grid_h64_T1024.npy`, `G_ref_N500.npy`, `fgap_S_h32_10_2000.npy`).

## Definitions used

Verbatim from the brief: \(\psi_0(x)=-\mathrm{frac}(1/x)\); \(\psi_k(x)=\psi_0(x/k)\); \(g(t)=|\zeta(1/2+it)|^2/(1/4+t^2)\); \(W(u)=(1/2\pi)\int g(t)\,e^{-iut}\,dt\); \(b_k=k(\log k+\gamma-H_k)\); \(G_{km}=\sqrt{km}\,W(\log(k/m))\); \(\delta_N^2=1-b^T G^{-1}b\); \(\Phi(N)=1+\sum_{b\le N}\varphi(b)\); \(Q_N\); \(F_N:=(1/4+Q_N/12)/\Phi(N)^2\).

## 1. W(0)

Closed form printed in `out_wave.txt`: \(\log(2\pi)-\gamma=1.260661401508\). Absolute and relative differences below are those printed against this closed form.

| \(T\) | raw zeta integral | tail-corrected | \(\lvert\mathrm{corr}-\mathrm{closed}\rvert\) | rel |
| --- | --- | --- | --- | --- |
| 50 | 1.2339441588 | 1.2608641178 | 2.027e-04 | 1.608e-04 |
| 200 | 1.2518052938 | 1.2607416396 | 8.024e-05 | 6.365e-05 |
| 1000 | 1.2583570724 | 1.2606566416 | 4.760e-06 | 3.776e-06 |

Sawtooth quadrature, both methods, printed:

| Method | \(I\) | \(\lvert I-\mathrm{closed}\rvert\) | rel vs closed | \(\lvert I-W_\zeta(0)\rvert\) | rel vs zeta \(W(0)\) |
| --- | --- | --- | --- | --- | --- |
| nsum | 1.260661401508 | 0.000e+00 | 0.000e+00 | 4.760e-06 | 3.776e-06 |
| quad+nsum | 1.260661401508 | 0.000e+00 | 0.000e+00 | 4.760e-06 | 3.776e-06 |

The 8-digit value \(1.2606614\) is certified by the direct sawtooth quadrature, which agrees with \(\log(2\pi)-\gamma\) to the printed precision. The zeta integral at \(T=1000\) with the mean-value tail correction reaches about 5 digits (absolute difference \(4.760\times 10^{-6}\), relative \(3.776\times 10^{-6}\)), which is the FLAG:

`FLAG: W(0) from zeta integral does not reach 8 digits vs closed form`

The output also prints `|corr(T=1000)-closed| = 4.760e-06 (rel 3.776e-06); zeta integral certifies ~5 digits`.

Crude tail bounds \(B_T\):

| \(T\) | \(B_T\) |
| --- | --- |
| 50.0 | 2.691996e-02 |
| 200.0 | 8.936346e-03 |
| 1000.0 | 2.299569e-03 |

The Task 1 table at \(u=0\) reports Re \(W=1.26065664\times 10^{0}\) with abs_err \(8.500\times 10^{-5}\) and rel_err \(6.742\times 10^{-5}\). That table error is the printed truncation/discretisation estimate at \(T=1000\), distinct from the closed-form difference above.

## 2. Decay of |W(u)|

Fits of \(|W|\) on \(u\in[1,20]\), copied from `out_wave.txt`:

| Fit | Parameter | Error / residual |
| --- | --- | --- |
| power-law \(\lvert W\rvert\sim u^{-p}\) | \(p=2.916446\) | se_p \(=0.087447\); RMS \(=0.8622\); max \(=2.7761\) |
| semi-log | \(q=0.409754\) | RMS \(=0.1188\) |
| \(e^{-u/2}(A u+B)\) | \(A=0.498249\), \(B=1.137282\) | RMS \(=0.0020\) |

The output does not print a relative error for these fit parameters. Local slopes \(\mathrm{d}\log|W|/\mathrm{d}\log u\):

| \(u\) | local slope |
| --- | --- |
| 1 | 0.1240376841220396 |
| 2 | -0.5058385769861524 |
| 5 | -1.8097612095215496 |
| 10 | -4.184451891572882 |
| 20 | -9.065519762796452 |

No abs/rel error is printed for the local slopes.

Comparison with the asymptotic \(W(u)\sim e^{-|u|/2}(|u|+1+\log 2\pi-\gamma)/2\) (from shifting the contour past the double pole at \(s=1\)):

| \(u\) | \(W_{\mathrm{num}}\) | \(W_{\mathrm{asym}}\) | diff |
| --- | --- | --- | --- |
| 1 | 9.82190926e-01 | 9.88845555e-01 | -6.655e-03 |
| 2 | 7.81998226e-01 | 7.83704868e-01 | -1.707e-03 |
| 5 | 2.97968134e-01 | 2.97995691e-01 | -2.756e-05 |
| 10 | 4.13058657e-02 | 4.13058433e-02 | 2.236e-08 |
| 15 | 4.77319144e-03 | 4.77330102e-03 | -1.096e-07 |
| 20 | 5.05273145e-04 | 5.05316232e-04 | -4.309e-08 |

The printed `diff` is the absolute difference. Relative differences are not printed on these lines. At the same \(u\), the Task 1 table abs_err / rel_err are: \(u=1\): \(1.688\times 10^{-5}\) / \(1.719\times 10^{-5}\); \(u=2\): \(1.491\times 10^{-4}\) / \(1.907\times 10^{-4}\); \(u=5\): \(5.946\times 10^{-5}\) / \(1.995\times 10^{-4}\); \(u=10\): \(2.106\times 10^{-5}\) / \(5.098\times 10^{-4}\); \(u=15\): \(4.288\times 10^{-6}\) / \(8.983\times 10^{-4}\); \(u=20\): \(6.728\times 10^{-6}\) / \(1.332\times 10^{-2}\).

As asked: fitted \(p=2.9164\) (se \(0.0874\)); \(|p-1|=1.9164\) (RH-type \(\sim 1-\varepsilon\)); \(|p-1/2|=2.4164\) (convexity \(\sim 1/2\)). The data follow exponential decay. A power law does not describe them (power-law RMS \(0.8622\) against exponential-model RMS \(0.0020\)), so the fitted exponent is not evidence for either alternative. The printed Task 1 verdict is: `Power-law inadequate vs exponential: data follow exp model better; fitted p is not evidence for either alternative.`

Zeta-integral \(W\) at \(u=\log(p/q)\) against the real-space reference, with and without the resonant tail term (`diff0` without resonant term, `diff1` with it; `node` is the 16- vs 24-node reference difference where printed):

| point | \(W_{\mathrm{ref}}\) | \(W_z\) (tail) | diff0 | \(W_z\) (+res) | diff1 | node |
| --- | --- | --- | --- | --- | --- | --- |
| \(n=1\) | 1.2606614015e+00 | 1.2606566416e+00 | -4.760e-06 | 1.2606566416e+00 | -4.760e-06 | 0.00e+00 |
| \(n=2\) | 1.0920688028e+00 | 1.0905921056e+00 | -1.477e-03 | 1.0920621336e+00 | -6.669e-06 | 2.22e-16 |
| \(n=3\) | 9.9593522364e-01 | 9.9480175496e-01 | -1.133e-03 | 9.9592751292e-01 | -7.711e-06 | 1.11e-16 |
| \(n=5\) | 8.7760941592e-01 | 8.7681082670e-01 | -7.986e-04 | 8.7761011776e-01 | 7.018e-07 | 1.11e-16 |
| \(n=10\) | 7.2584456471e-01 | 7.2534972991e-01 | -4.948e-04 | 7.2584514293e-01 | 5.782e-07 | 1.11e-16 |
| \(n=100\) | 3.4342865631e-01 | 3.4334077004e-01 | -8.789e-05 | 3.4342413983e-01 | -4.516e-06 | 0.00e+00 |
| \(n=1000\) | 1.4496973102e-01 | 1.4496512767e-01 | -4.603e-06 | 1.4496512767e-01 | -4.603e-06 | 2.78e-17 |
| \(n=10000\) | 5.7355145945e-02 | 5.7355187079e-02 | 4.113e-08 | 5.7355187079e-02 | 4.113e-08 | 9.71e-17 |
| \(n=100000\) | 2.1777957359e-02 | 2.1777807808e-02 | -1.496e-07 | 2.1777807808e-02 | -1.496e-07 | 7.98e-17 |
| \(3/2\) | 1.0804785215e+00 | 1.0797624265e+00 | -7.161e-04 | 1.0804683835e+00 | -1.014e-05 | (not printed) |
| \(5/3\) | 1.0594795246e+00 | 1.0591008460e+00 | -3.787e-04 | 1.0594720250e+00 | -7.500e-06 | (not printed) |
| \(7/4\) | 1.0552683902e+00 | 1.0550411699e+00 | -2.272e-04 | 1.0552752991e+00 | 6.909e-06 | (not printed) |

The printed note: at \(u=\log(p/q)\) with small \(p,q\) the truncated zeta integral without the resonant term can differ from \(W_{\mathrm{ref}}\) by up to \(\sim 1.48\times 10^{-3}\); the Task 1 table abs_err column (truncation/discretisation at \(T=1000\)) does not cover such rationals. Relative errors for these diffs are not printed; the absolute diffs are the columns `diff0` and `diff1`.

Excerpt of the \(W\) table (Re \(W\) at \(T=1000\) with tail correction). The full table in `out_wave.txt` has 233 rows. Im \(W\) is printed as `-0.000e+00` at every tabulated \(u\), consistent with evenness of \(g\). The brief’s “0.25-spacing near 0” was interpreted, as printed, as \(u=0.025,0.050,\ldots,1.000\) on \((0,1]\), plus \(0.25,0.75,1.25,1.75\).

| \(u\) | Re \(W\) | Im \(W\) | abs_err | rel_err |
| --- | --- | --- | --- | --- |
| 0.0000 | 1.26065664e+00 | -0.000e+00 | 8.500e-05 | 6.742e-05 |
| 0.1000 | 1.15501854e+00 | -0.000e+00 | 3.513e-05 | 3.041e-05 |
| 0.2500 | 1.09738059e+00 | -0.000e+00 | 1.482e-05 | 1.351e-05 |
| 0.5000 | 1.05807898e+00 | -0.000e+00 | 4.085e-04 | 3.861e-04 |
| 1.0000 | 9.82190926e-01 | -0.000e+00 | 1.688e-05 | 1.719e-05 |
| 2.0000 | 7.81998226e-01 | -0.000e+00 | 1.491e-04 | 1.907e-04 |
| 3.0000 | 5.87338689e-01 | -0.000e+00 | 1.030e-04 | 1.754e-04 |
| 5.0000 | 2.97968134e-01 | -0.000e+00 | 5.946e-05 | 1.995e-04 |
| 8.0000 | 9.39650383e-02 | -0.000e+00 | 1.932e-05 | 2.056e-04 |
| 10.0000 | 4.13058657e-02 | -0.000e+00 | 2.106e-05 | 5.098e-04 |
| 15.0000 | 4.77319144e-03 | -0.000e+00 | 4.288e-06 | 8.983e-04 |
| 20.0000 | 5.05273145e-04 | -0.000e+00 | 6.728e-06 | 1.332e-02 |

## 3. Gram matrix and delta_N^2

Per-\(N\) table from `out_wave.txt`. \(\delta^2_i\) uses interpolated \(W\) (the version the brief specifies); \(\delta^2_d\) uses \(W\) at exact \(u=\log(k/m)\) with resonant tail; \(\delta^2_r\) is the real-space reference. Absolute differences to the reference are printed. Relative errors for \(\delta^2\) itself are not printed; the printed `prop_err` lines give a propagated absolute error.

| \(N\) | \(\delta^2_i\) | \(\delta^2_d\) | \(\delta^2_r\) | \(\lvert\delta^2_i-\delta^2_r\rvert\) | \(\lvert\delta^2_d-\delta^2_r\rvert\) | cond\(_i\) | cond\(_d\) | cond\(_r\) | #int | #asy | ridge |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 0.85821152 | 0.85821205 | 0.85821205 | 5.354e-07 | 2.220e-16 | 1.000e+00 | 1.000e+00 | 1.000e+00 | 1 | 0 | none |
| 2 | 0.85380934 | 0.85274228 | 0.85274149 | 1.068e-03 | 7.907e-07 | 1.504e+01 | 1.597e+01 | 1.597e+01 | 4 | 0 | none |
| 5 | 0.84795556 | 0.84717102 | 0.84717048 | 7.851e-04 | 5.412e-07 | 8.155e+01 | 8.826e+01 | 8.826e+01 | 25 | 0 | none |
| 10 | 0.84691380 | 0.84625203 | 0.84625147 | 6.623e-04 | 5.588e-07 | 3.133e+02 | 3.415e+02 | 3.416e+02 | 100 | 0 | none |
| 20 | 0.84667631 | 0.84601595 | 0.84601544 | 6.609e-04 | 5.119e-07 | 1.243e+03 | 1.380e+03 | 1.380e+03 | 400 | 0 | none |
| 50 | 0.84664734 | 0.84596750 | 0.84596711 | 6.802e-04 | 3.901e-07 | 7.943e+03 | 8.924e+03 | 8.925e+03 | 2500 | 0 | none |
| 100 | 0.84664249 | 0.84595594 | 0.84595556 | 6.869e-04 | 3.787e-07 | 3.404e+04 | 3.717e+04 | 3.717e+04 | 10000 | 0 | none |
| 200 | 0.84662590 | 0.84594859 | 0.84594845 | 6.775e-04 | 1.361e-07 | 2.011e+05 | 1.529e+05 | 1.529e+05 | 40000 | 0 | none |

Printed propagated errors and max \(|G-G_r|\) in \(W\) units:

| \(N\) | prop_err interp | prop_err direct | \(\lvert G_i-G_r\rvert_W\) | \(\lvert G_d-G_r\rvert_W\) | max \(\lvert G_i-G_r\rvert\) | max \(\lvert G_d-G_r\rvert\) |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 5.354e-07 | 0.000e+00 | 4.760e-06 | 0.000e+00 | 4.760e-06 | 0.000e+00 |
| 2 | 1.161e-03 | 7.907e-07 | 9.799e-03 | 6.669e-06 | 1.386e-02 | 9.432e-06 |
| 5 | 8.708e-04 | 5.413e-07 | 9.799e-03 | 1.014e-05 | 2.772e-02 | 3.041e-05 |
| 10 | 8.144e-04 | 5.589e-07 | 1.035e-02 | 2.503e-05 | 6.929e-02 | 1.502e-04 |
| 20 | 8.439e-04 | 5.124e-07 | 1.035e-02 | 7.835e-05 | 1.386e-01 | 1.051e-03 |
| 50 | 8.836e-04 | 3.928e-07 | 1.233e-02 | 7.835e-05 | 3.465e-01 | 2.637e-03 |
| 100 | 9.167e-04 | 3.876e-07 | 1.236e-02 | 1.162e-04 | 6.938e-01 | 8.980e-03 |
| 200 | 9.383e-04 | 1.948e-07 | 1.236e-02 | 2.328e-04 | 1.388e+00 | 3.268e-02 |

Asymptotic entry count is 0 because the output prints \(\log(200)=5.2983\le 20\). No ridge was needed (ridge column blank on every row).

(a) Reference Gram matrix. After \(y=1/x\) and 1-periodicity, the script evaluates \(G_{km}=d\int_0^1\mathrm{frac}(k'z)\,\mathrm{frac}(m'z)\,\mathrm{trigamma}(z)\,dz\) with \(d=\gcd(k,m)\), \(k'=k/d\), \(m'=m/d\), by Gauss–Legendre quadrature on the pieces where the fractional parts are smooth. The printed node check (16 vs 24 nodes) on the Task 1 reference points is at most \(2.22\times 10^{-16}\).

(b) Spline interpolation of the \(W\) table is only good to about \(1.236\times 10^{-2}\) in \(W\) units (printed max \(\lvert G_i-G_r\rvert_W\) at \(N=100,200\)) and about \(6.6\times 10^{-4}\) to \(6.9\times 10^{-4}\) in \(\delta^2\) for \(N\ge 10\). \(W\) has kinks at every \(u=\log(p/q)\) and a cusp at \(u=0\), and those are exactly the points the Gram matrix needs.

(c) Printed checks: \(\lvert b_1-(\gamma-1)\rvert=0.000000\times 10^{0}\). For \(k=1,2,5\), \(b_k\) against \(-k\,\mathrm{nsum}\,\mathrm{frac}[y]/y^2\): diffs \(0.000\times 10^{0}\), \(-5.551\times 10^{-17}\), \(7.216\times 10^{-16}\).

Sanity, as printed: every tabulated \(\delta_N^2\) lies in \([0,1]\); `delta_N^2(ref) monotone non-increasing on tested N.`; `delta_N^2(ref) >= LB for every tested N: True`. Lower bound `LB = 0.8458823030`. Also printed: `delta_1^2 theory ~ 0.8582120514`.

## 4. Haar wavelet localisation of g

The output flags the change: `NOTE: T = 1024 (not 1000) so dyadic cells align with the zeta grid.` The \(j=0\) coefficient is 0 by symmetry; printed note: `j=0 Haar detail coefficients vanish (g even); j=0 energy is numerical roundoff only.` Printed \(j=0\) values: \(\sqrt{E}=2.7157\times 10^{-18}\), \(\max|d|=2.7157\times 10^{-18}\).

`tailL2_uni` is \(1.105\times 10^{-7}\) on every scale (the uniform \(L^2\) bound \(2 M_4/(3T^3)\) on \(\lvert t\rvert>T\)); `sqrt(tL2)` is \(3.324\times 10^{-4}\).

| \(j\) | width | n_coef | \(\sqrt{E}\) | \(\max\lvert d\rvert\) | \(t_{\max}\) | tailL2_uni | sqrt(tL2) | tailE_ex | sqrt(tEex) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | 2048.000 | 1 | 2.7157e-18 | 2.7157e-18 | 0.00 | 1.105e-07 | 3.324e-04 | n/a | n/a |
| 1 | 1024.000 | 2 | 1.7421e-01 | 1.2319e-01 | -512.00 | 1.105e-07 | 3.324e-04 | n/a | n/a |
| 2 | 512.000 | 4 | 2.4547e-01 | 1.7358e-01 | 256.00 | 1.105e-07 | 3.324e-04 | 1.750e-09 | 4.183e-05 |
| 3 | 256.000 | 8 | 3.4501e-01 | 2.4396e-01 | 128.00 | 1.105e-07 | 3.324e-04 | 4.916e-10 | 2.217e-05 |
| 4 | 128.000 | 16 | 4.8320e-01 | 3.4167e-01 | 64.00 | 1.105e-07 | 3.324e-04 | 2.304e-10 | 1.518e-05 |
| 5 | 64.000 | 32 | 6.7027e-01 | 4.7395e-01 | -32.00 | 1.105e-07 | 3.324e-04 | 4.441e-10 | 2.107e-05 |
| 6 | 32.000 | 64 | 9.1631e-01 | 6.4792e-01 | -16.00 | 1.105e-07 | 3.324e-04 | 1.059e-09 | 3.254e-05 |
| 7 | 16.000 | 128 | 1.2545e+00 | 8.8700e-01 | -8.00 | 1.105e-07 | 3.324e-04 | 3.674e-09 | 6.061e-05 |
| 8 | 8.000 | 256 | 1.7333e+00 | 1.2252e+00 | 4.00 | 1.105e-07 | 3.324e-04 | 1.248e-08 | 1.117e-04 |
| 9 | 4.000 | 512 | 2.4153e+00 | 1.7078e+00 | -2.00 | 1.105e-07 | 3.324e-04 | 2.100e-08 | 1.449e-04 |
| 10 | 2.000 | 1024 | 3.1375e+00 | 2.2185e+00 | -1.00 | 1.105e-07 | 3.324e-04 | 2.294e-08 | 1.515e-04 |
| 11 | 1.000 | 2048 | 3.1807e+00 | 2.2478e+00 | 0.50 | 1.105e-07 | 3.324e-04 | 1.307e-08 | 1.143e-04 |
| 12 | 0.500 | 4096 | 1.8898e+00 | 1.3014e+00 | -0.25 | 1.105e-07 | 3.324e-04 | 4.166e-09 | 6.454e-05 |

No per-coefficient abs/rel error is printed. Parseval: \(\lVert g\rVert^2[-T,T]=3.668504\times 10^{1}\), scaling \(c_0^2=3.052629\times 10^{-2}\), \((c_0^2+\sum_j E_j)/\lVert g\rVert^2=0.9733\). Largest scale energy at \(j=11\) (\(\sqrt{E}=3.1807\times 10^{0}\)). The locations of \(\max|d|\) sit at small \(\lvert t\rvert\) for the finest scales (\(j=11\): \(t=0.50\); \(j=12\): \(t=-0.25\)), so the scale energies are dominated by the peak of \(g\) at \(t=0\).

Scale-decay fits (log2 of energy versus \(j\)):

| range | \(s\) | se | RMS |
| --- | --- | --- | --- |
| \(j=1..12\) | -0.7662 | 0.0723 | 0.7893 |
| \(j=6..12\) | -0.4767 | 0.1764 | 0.7887 |

Relative errors for \(s\) are not printed.

Position-decay, blocks \(i=3..9\), \(\log(\mathrm{val})=c+\beta\log(t_{\mathrm{block}})\). CI is the printed interval. \(\kappa\) is the printed log-corrected exponent.

| \(j\) | env | \(\beta\) | se | CI | \(\kappa\) | se\(_k\) | RMS free | RMS fix \(-2\) | RMS fix \(-1.5\) | RMS log |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 8 | max | -1.402 | 0.053 | [-1.508, -1.296] | 2.481 | 0.281 | 0.1644 | 0.8456 | 0.2136 | 0.2075 |
| 8 | rms | -1.683 | 0.030 | [-1.742, -1.624] | 1.327 | 0.131 | 0.0917 | 0.4491 | 0.2696 | 0.0969 |
| 9 | max | -1.080 | 0.117 | [-1.314, -0.846] | 3.962 | 0.289 | 0.3633 | 1.3261 | 0.6863 | 0.2131 |
| 9 | rms | -1.372 | 0.107 | [-1.587, -1.158] | 2.742 | 0.295 | 0.3330 | 0.9316 | 0.3771 | 0.2179 |
| 10 | max | -0.965 | 0.083 | [-1.130, -0.799] | 4.398 | 0.166 | 0.2567 | 1.4582 | 0.7854 | 0.1228 |
| 10 | rms | -1.315 | 0.078 | [-1.471, -1.160] | 2.937 | 0.178 | 0.2410 | 0.9793 | 0.3516 | 0.1318 |
| 11 | max | -0.903 | 0.089 | [-1.081, -0.725] | 4.668 | 0.144 | 0.2755 | 1.5459 | 0.8726 | 0.1062 |
| 11 | rms | -1.238 | 0.083 | [-1.405, -1.072] | 3.271 | 0.158 | 0.2585 | 1.0870 | 0.4454 | 0.1167 |
| 12 | max | -0.842 | 0.086 | [-1.013, -0.671] | 4.922 | 0.086 | 0.2656 | 1.6273 | 0.9502 | 0.0634 |
| 12 | rms | -1.201 | 0.082 | [-1.366, -1.036] | 3.426 | 0.140 | 0.2555 | 1.1366 | 0.4868 | 0.1037 |

On every printed row, the smaller RMS among the two fixed slopes is \(\beta=-1.5\). The printed CI contains \(-2\) on no row. The printed CI contains \(-1.5\) for \(j=8\) max and \(j=9\) rms only. Log-corrected RMS is smaller than the free power-law RMS for every row with \(j\ge 9\), and is not smaller for either \(j=8\) row.

Over \(t\le 1024\), most printed envelope slopes are shallower than both \(-2\) (the \(|\zeta|^2=O(t^\varepsilon)\) value) and \(-1.5\) (convexity). The exception in the printed table is \(j=8\) rms: \(\beta=-1.683\), CI \([-1.742,-1.624]\), which is steeper than \(-1.5\) and shallower than \(-2\). Of the two fixed slopes, \(-1.5\) has the smaller residual on every row. The log-corrected model \(t^{-2}(\log t)^\kappa\) has a smaller residual than the free power law for \(j\ge 9\). A fit over this range is not an asymptotic exponent (compare Task 6, where the fitted power for \(\max|\zeta|^2\) exceeds the proven convexity exponent \(1/2\)). The scale table does not discriminate. The printed general note is: `T<=1024 cannot separate t^eps from powers of log t.`

## 5. Task 4 cross-validation (FAILS)

Exact rational \(Q_N\) for \(N=10,20\) are printed in full in `out_wave.txt`. For \(N\ge 50\) the text file prints an abbreviated rational; the float value is printed in parentheses. \(\delta^2\) at \(N=500\) is available only from the reference Gram matrix.

| \(N\) | \(\Phi(N)\) | \(Q_N\) (printed) | \(Q_N\) float | \(F_N\) | \(\delta^2_i\) | \(\delta^2_d\) | \(\delta^2_r\) | \(\lvert F_N-\delta^2_r\rvert\) | rel |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 10 | 33 | 2651/315 | 8.415873015873016 | 0.0008735746 | 0.84691380 | 0.84625203 | 0.84625147 | 8.454e-01 | 9.990e-01 |
| 20 | 129 | 430398394/14549535 | 29.581591026792264 | 0.0001631592 | 0.84667631 | 0.84601595 | 0.84601544 | 8.459e-01 | 9.998e-01 |
| 50 | 775 | 788643699655...(22 digits)/860845695623...(20 digits) | 91.612666900052034 | 0.0000131270 | 0.84664734 | 0.84596750 | 0.84596711 | 8.460e-01 | 1.000e+00 |
| 100 | 3045 | 327330957996...(42 digits)/174300938074...(40 digits) | 187.796440807142773 | 0.0000017148 | 0.84664249 | 0.84595594 | 0.84595556 | 8.460e-01 | 1.000e+00 |
| 200 | 12233 | 987067016053...(90 digits)/210808493020...(88 digits) | 468.229245373699200 | 0.0000002624 | 0.84662590 | 0.84594859 | 0.84594845 | 8.459e-01 | 1.000e+00 |
| 500 | 76117 | 892821220557...(218 digits)/782474597424...(215 digits) | 1141.022626800085618 | 0.0000000165 | n/a | n/a | 0.84594091 | 8.459e-01 | 1.000e+00 |

FLAG, verbatim:

`FLAG: Task 4 cross-validation FAILS: |F_N - delta^2_ref|=8.460e-01 vs Gram W-error scale max|G_interp-G_ref|_W~1.236e-02 ratio=68.46`

Checks that each side is computed as specified. \(Q_N\) is formed by exact integer arithmetic (printed as a rational, or an abbreviated rational with digit counts). The script compares that rational with the Jordan-totient identity and with a float evaluation, and raises a FLAG on mismatch; `out_wave.txt` contains neither `Q_N identity mismatch` nor `Q_N float mismatch`. The integral identity \(1/4+Q_N/12=\int_0^1\bigl(\sum_e M(N/e)\,\mathrm{frac}(e x)\bigr)^2\,dx\) is printed at \(N=10\): `1/4+Q/12=0.951322751323 int=0.951322751323 diff=-4.441e-16`, and at \(N=20\): `1/4+Q/12=2.715132585566 int=2.715132585566 diff=-4.441e-16`. The Gram side agrees with the independent real-space reference to the absolute differences in Section 3 (direct construction \(\lvert\delta^2_d-\delta^2_r\rvert\le 7.907\times 10^{-7}\) on the tabulated \(N\)).

### Why the two quantities differ

The following is an elementary argument that the numerics confirm. It is not part of the brief. After \(y=1/x\) the error is \(\int_0^\infty\lvert 1_{y>1}-f(y)\rvert^2\,dy/y^2\) with \(f=-\sum a_k\mathrm{frac}(k y)\), which is 1-periodic. Folding onto \([0,1)\) gives \(\int_0^1\bigl[f^2/y^2+(1-f)^2 w(y)\bigr]\,dy\) with \(w(y)=\sum_{n\ge 1}(y+n)^{-2}=\mathrm{trigamma}(1+y)\). Minimising pointwise gives \(\delta_N^2\ge\mathrm{LB}=\int_0^1 w/(1+y^2 w)\,dy\) for every \(N\). Printed: `LB = 0.8458823030` and `delta_N^2(ref) >= LB for every tested N: True`. Simplest instance: \(N=1\) gives \(\delta_1^2=1-(\gamma-1)^2/(\log 2\pi-\gamma)\), printed as `delta_1^2=0.8582120514`, against `F_1=1/12=0.0833333333`.

The identity \(\Phi(N)^2\int D_N^2=1/4+Q_N/12\) is a statement about the Farey side. Its integral form \(\int_0^1\bigl(\sum_e M(N/e)\,\mathrm{frac}(e x)\bigr)^2dx=1/4+Q_N/12\) holds numerically (checks at \(N=10,20\) above). What fails is its identification with \(\delta_N^2\) for this dictionary. As an observation, not a redefinition: the Nyman–Beurling / Baez-Duarte dictionary uses \(\mathrm{frac}(1/(k x))\) on \((0,1)\), the opposite dilation direction.

## 6. Decay exponent alpha (Task 5)

Fits from `out_wave.txt`. OLS 95% CI is printed. Autocorrelation-adjusted CI is printed only for the two `*_all` series. RMS and max residual are log-space residuals of the power fit. Relative errors for \(\alpha\) are not printed; se is the printed absolute standard error.

| series | \(N\) set | \(\alpha\) | se | OLS 95% CI | adj. CI | RMS | max | lag-1 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| delta_ref | 20,50,100,200 | 3.3961e-05 | 9.0202e-06 | [-4.8498e-06, 7.2772e-05] | (not printed) | 1.0869e-05 | 1.5230e-05 | -5.1463e-01 |
| delta_ref | 50,100,200,500 | 1.3190e-05 | 1.6184e-06 | [6.2270e-06, 2.0154e-05] | (not printed) | 1.9500e-06 | 2.2888e-06 | -5.2155e-01 |
| delta_ref | all \(N\in[50,500]\) | 1.2479e-05 | 1.0431e-07 | [1.2274e-05, 1.2684e-05] | [-3.7721e-06, 2.8729e-05] (n_eff=3.00) | 1.3039e-06 | 4.6402e-06 | 9.9397e-01 |
| delta_interp | 20,50,100,200 | 2.4572e-05 | 3.9169e-06 | [7.7192e-06, 4.1425e-05] | (not printed) | 4.7195e-06 | 7.9346e-06 | -6.9708e-01 |
| delta_direct | 20,50,100,200 | 3.4136e-05 | 8.9952e-06 | [-4.5671e-06, 7.2839e-05] | (not printed) | 1.0838e-05 | 1.5238e-05 | -5.1548e-01 |
| \(F_N\) | 50,100,200,500 | 2.8875e+00 | 4.2082e-02 | [2.7064e+00, 3.0686e+00] | (not printed) | 5.0705e-02 | 8.4568e-02 | -7.0668e-01 |
| \(F_N\) | all \(N\in[50,500]\) | 2.9048e+00 | 1.9857e-03 | [2.9009e+00, 2.9087e+00] | [2.8909e+00, 2.9186e+00] (n_eff=38.09) | 2.4821e-02 | 9.7797e-02 | 8.4425e-01 |

For \(\delta_N^2\), \(\alpha\) is about \(10^{-5}\): the quantity does not decay. Saturating fit, printed: `d_inf=8.4593e-01 se=4.0856e-07 C=2.9394e-04 a=5.1471e-01 se_a=1.0107e-02 (LB=8.4588e-01)`. No se is printed for \(C\). Printed Task 5 verdict lines state that each \(\delta\) series does not decay and saturates at \(d_\infty\sim 8.4593\times 10^{-1}\) with \(\mathrm{LB}=8.4588\times 10^{-1}\).

For \(F_N\): \(\alpha=2.8875\) on the 4-point set \(\{50,100,200,500\}\) and \(\alpha=2.9048\) on all \(N\in[50,500]\). Printed \(\varepsilon=3-\alpha\): \(1.1249\times 10^{-1}\) (CI \([-6.8569\times 10^{-2},2.9356\times 10^{-1}]\)) on the 4-point set, and \(9.5207\times 10^{-2}\) (CI \([9.1305\times 10^{-2},9.9110\times 10^{-2}]\); adjusted CI in JSON \([8.1351\times 10^{-2},1.0906\times 10^{-1}]\)) on all \(N\). Distance \(\lvert\alpha-3\rvert\) is that printed \(\varepsilon\). Distance \(\lvert\alpha-2\rvert\) is not printed as a separate field. The printed verdict is: `alpha=3 in OLS CI? False; in adj CI? False; alpha=2 in OLS CI? False; in adj CI? False`.

Residual RMS of models on all \(N\in[50,500]\):

| series | RMS (a) \(C N^{-\alpha}\) | RMS (b) \(C N^{-3}\) | RMS (d) \(C N^{-3}(\log N)^c\) | \(c\) | se of \(c\) |
| --- | --- | --- | --- | --- | --- |
| \(\delta^2\) (ref) | 1.3039e-06 | 1.7697e+00 | 4.8641e-07 | -1.7685e-04 | 3.3594e-06 |
| \(F_N\) | 2.4821e-02 | 6.1404e-02 | 2.2008e-02 | 1.6778e+00 | 1.5200e-01 |

For \(F_N\), model (d) also prints `logC=-9.2979e-01 se=9.7569e-02`. RMS for the fixed \(\alpha=2\) model is computed in the script but not printed.

Residual pattern for \(F_N\) on all \(N\in[50,500]\): lag-1 autocorrelation \(8.4425\times 10^{-1}\) (Mertens-function fluctuations), so the OLS interval is too narrow. The adjusted CI is the wider printed interval \([2.8909,2.9186]\). For \(\delta_N^2\) on the same dense set, lag-1 is \(9.9397\times 10^{-1}\) and n_eff is printed as \(3.00\).

Interpretation. For the quantity the brief calls \(\delta_N^2\), the data are consistent with neither \(\alpha\to 3\) nor \(\alpha\to 2\), because the quantity converges to a positive constant (saturating \(d_\infty\sim 8.4593\times 10^{-1}\), above \(\mathrm{LB}\)). This is a property of the dictionary, not a statement about RH. For the Farey quantity, \(\alpha\) is about \(2.9\) on \(N\le 500\), \(\alpha=2\) is far outside every printed interval, pure \(N^{-3}\) is outside the fitted intervals, but \(N^{-3}(\log N)^c\) fits slightly better than a free power (RMS \(2.2008\times 10^{-2}\) against \(2.4821\times 10^{-2}\)). The data are compatible with \(N^{-3}\) times a power of \(\log N\) and equally with a fixed shortfall \(\varepsilon\) of about \(0.1\). \(N\le 500\) cannot separate these.

## 7. Task 6 — exploratory localisation probe (proves nothing)

EXPLORATORY PROBE — proves nothing.

Window used by the script (the output tables do not reprint the formula): on each band \([R,2R]\), the Hann-type weight is \(\varphi(t/R)\) with \(\varphi(x)=\sin^2(\pi(x-1))\) for \(x\in[1,2]\) and \(0\) otherwise. \(S(t)=\lvert\zeta(1/2+it)\rvert^2\). \(A(R)\) is the windowed average of \(S\); \(A_{\mathrm{pred}}\) is the same average of \(\log(t/(2\pi))+2\gamma\); \(M_4(R)\) is the windowed average of \(S^2\); L2_Hann is \(\int_R^{2R}\varphi(t/R)\,g(t)^2\,dt\); L2_sharp uses the unweighted band. Grid in JSON: \(t\in[10,2000]\), \(h=1/32\), \(n=63681\). Required \(R\) are marked Y: \(10,50,200,1000\). Extra \(R\): \(20,100,500\).

Per-\(R\) values (quadrature abs/rel from the second table in `out_fgap.txt`):

| \(R\) | req | L2_Hann | L2_sharp | \(R^3 L_2\) | \(A(R)\) | \(A_{\mathrm{pred}}\) | \(A/A_{\mathrm{pred}}\) | \(M_4(R)\) | \(M_{4,\mathrm{lo}}\) | max \(S\) | \(t_{\max}\) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 10 | Y | 0.000440 | 0.001507 | 0.440450 | 1.821272 | 2.017213 | 0.902866 | 6.505614 | 2.727853 | 5.478179 | 17.88258 |
| 20 | . | 0.000226 | 0.000327 | 1.808679 | 2.870311 | 2.710360 | 1.059015 | 16.65386 | 6.772801 | 8.657685 | 35.39273 |
| 50 | Y | 3.268572e-05 | 6.605659e-05 | 4.085715 | 3.646224 | 3.626651 | 1.005397 | 36.70820 | 17.56713 | 20.04479 | 90.72386 |
| 100 | . | 6.863524e-06 | 1.695250e-05 | 6.863524 | 4.318059 | 4.319798 | 0.999597 | 62.95151 | 31.85842 | 36.75511 | 199.65179 |
| 200 | Y | 1.406179e-06 | 3.117583e-06 | 11.24944 | 5.013930 | 5.012945 | 1.000197 | 101.37876 | 53.48895 | 57.30839 | 371.54547 |
| 500 | . | 1.557518e-07 | 3.645308e-07 | 19.46897 | 5.929593 | 5.929236 | 1.000060 | 174.79692 | 97.06619 | 88.48215 | 897.83639 |
| 1000 | Y | 2.802262e-08 | 6.943265e-08 | 28.02262 | 6.622294 | 6.622383 | 0.999987 | 251.39437 | 144.56909 | 127.03491 | 1.967268e+03 |

Quadrature errors (abs/rel), required \(R\) only, for the columns used below:

| \(R\) | L2_Hann | \(R^3 L_2\) | \(A(R)\) | \(A_{\mathrm{pred}}\) | \(A/A_{\mathrm{pred}}\) | \(M_4\) | max \(S\) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 10 | 1.7e-12/3.8e-09 | 1.7e-09/3.8e-09 | 5.8e-09/3.2e-09 | 1.2e-10/5.8e-11 | 2.8e-09/3.1e-09 | 1.6e-08/2.4e-09 | 5.5e-15/1.0e-15 |
| 50 | 5.4e-17/1.7e-12 | 6.8e-12/1.7e-12 | 2.4e-12/6.5e-13 | 1.9e-13/5.3e-14 | 7.1e-13/7.1e-13 | 3.2e-10/8.8e-12 | 3.3e-12/1.6e-13 |
| 200 | 3.5e-17/2.5e-11 | 2.8e-10/2.5e-11 | 9.1e-12/1.8e-12 | 5.9e-15/1.2e-15 | 1.8e-12/1.8e-12 | 5.5e-10/5.4e-12 | 5.9e-10/1.0e-11 |
| 1000 | 4.1e-23/1.5e-15 | 4.2e-14/1.5e-15 | 3.1e-14/4.6e-15 | 6.6e-15/1.0e-15 | 4.7e-15/4.7e-15 | 3.4e-13/1.3e-15 | 1.0e-08/7.9e-11 |

Fits (log-space OLS; 95% CI = Student \(t\) on \(n-2\) dof). Relative errors for \(\beta\) and \(\kappa\) are not printed; the printed \(\pm\) is the absolute se.

| series | set | \(\beta\) | se | 95% CI | RMS power | \(\kappa\) | se | 95% CI | RMS log | smaller RMS |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| \(A(R)\) | n=4 | 0.276117 | 0.0444 | [0.0852776, 0.466956] | 0.150834 | 1.17682 | 0.051 | [0.957592, 1.39605] | 0.0416123 | log-power (ratio 3.625) |
| \(A(R)\) | n=7 | 0.260426 | 0.0285 | [0.187157, 0.333696] | 0.116638 | 1.12627 | 0.0542 | [0.986985, 1.26556] | 0.0524807 | log-power (ratio 2.222) |
| \(M_4(R)\) | n=4 | 0.788487 | 0.0863 | [0.417185, 1.15979] | 0.293466 | 3.32209 | 0.0255 | [3.21234, 3.43184] | 0.0208323 | log-power (ratio 14.09) |
| \(M_4(R)\) | n=7 | 0.770508 | 0.0525 | [0.635474, 0.905542] | 0.21496 | 3.29203 | 0.0357 | [3.20016, 3.3839] | 0.0346144 | log-power (ratio 6.21) |
| max \(S\) | n=4 | 0.688885 | 0.0541 | [0.455988, 0.921782] | 0.184075 | 2.87755 | 0.157 | [2.20165, 3.55346] | 0.128297 | log-power (ratio 1.435) |
| max \(S\) | n=7 | 0.699161 | 0.0388 | [0.599494, 0.798828] | 0.15866 | 2.96427 | 0.121 | [2.65347, 3.27506] | 0.117102 | log-power (ratio 1.355) |
| \(R^3 L_2\) | n=4 | 0.88758 | 0.141 | [0.282134, 1.49303] | 0.478527 | 3.78091 | 0.159 | [3.09818, 4.46365] | 0.129593 | log-power (ratio 3.693) |
| \(R^3 L_2\) | n=7 | 0.841371 | 0.0884 | [0.614186, 1.06856] | 0.361655 | 3.63455 | 0.157 | [3.23025, 4.03884] | 0.152329 | log-power (ratio 2.374) |

Mean-value comparison: RMS\((A-A_{\mathrm{pred}})\) is \(0.0984591\) on the n=4 set and \(0.09589\) on the n=7 set (no free parameters). Printed: `Mean-value check A/A_pred: max |A/A_pred - 1| over R>=50 is 0.00539704 at R=50; |A/A_pred - 1| at R=1000 is 1.34013e-05.`

Verdict sentences from `out_fgap.txt`, kept with the label EXPLORATORY PROBE — proves nothing:

- Fitted beta for windowed average A(R) (n=4 power law): beta = 0.276117, 95% CI [0.0852776, 0.466956].
- Fitted beta for max S on [R,2R] (n=4 power law): beta = 0.688885, 95% CI [0.455988, 0.921782].
- A(R): among R^beta vs (log R)^kappa models, n=4 better=log-power (RMS ratio 3.625); n=7 better=log-power (RMS ratio 2.222).
- M4(R): among R^beta vs (log R)^kappa models, n=4 better=log-power (RMS ratio 14.09); n=7 better=log-power (RMS ratio 6.21).
- max S: among R^beta vs (log R)^kappa models, n=4 better=log-power (RMS ratio 1.435); n=7 better=log-power (RMS ratio 1.355).
- R^3*L2(Hann): among R^beta vs (log R)^kappa models, n=4 better=log-power (RMS ratio 3.693); n=7 better=log-power (RMS ratio 2.374).
- Over R <= 1000, a (log R)^kappa-type growth and a small power R^beta cannot be separated when beta*log(R) is comparable to c*log(log R) variation; at 95% the smallest beta the data could exclude is not below the upper CI endpoint 0.466956 (for A(R), n=4 power-law beta).
- Windowed L2 (mean-square) integrals are averages over bands and do not constrain pointwise suprema beyond the sampled range [10,2000] and bracket [R,2R].
- Each fit uses only 4 or 7 data points; confidence intervals are correspondingly wide.
- Mean-value check A/A_pred: max |A/A_pred - 1| over R>=50 is 0.00539704 at R=50; |A/A_pred - 1| at R=1000 is 1.34013e-05.
- A 95% CI for beta that excludes 0 is expected for any quantity growing like a power of log R over a finite range; it is not evidence of power-law growth.
- The fitted beta for max S (0.688885) exceeds 1/2, the exponent of the proven convexity bound for |zeta|^2; a finite-range fit is therefore not an asymptotic exponent.
- A(R): largest power-law exponent not excluded by this fit (upper 95% CI beta), n=4: 0.466956; n=7: 0.333696.
- M4(R): largest power-law exponent not excluded by this fit (upper 95% CI beta), n=4: 1.15979; n=7: 0.905542.
- max S: largest power-law exponent not excluded by this fit (upper 95% CI beta), n=4: 0.921782; n=7: 0.798828.
- R^3*L2(Hann): largest power-law exponent not excluded by this fit (upper 95% CI beta), n=4: 1.49303; n=7: 1.06856.

## 8. What these numerics cannot decide

- The exact exponent at infinity of \(\lvert W(u)\rvert\), of the Farey quantity \(F_N\), or of \(\lvert\zeta(1/2+it)\rvert^2\).
- Any fixed-\(\varepsilon\) shortfall: \(N^{-(3-\varepsilon)}\) against \(N^{-3}\log^c N\) on \(N\le 500\); \(t^\varepsilon\) against log powers on \(t\le 2000\).
- The truth of the F-Gap pointwise claim. Mean-square information over bands gives no pointwise bound beyond the sampled range.
- Whether a different dictionary would restore the Task 4 identity. That was not tested here.
- Anything about zeros off the critical line. No zero was located or tested.

Nothing here proves or disproves RH.

## Deviations from the brief and flags

- 8 digits of \(W(0)\) are not reached by the zeta integral (FLAG below). The sawtooth quadrature matches the closed form to the printed precision.
- Haar analysis uses \(T=1024\) instead of \(1000\), so dyadic cells align with the zeta grid.
- “0.25-spacing near 0” was interpreted as \(u=0.025,0.050,\ldots,1.000\) on \((0,1]\), plus \(0.25,0.75,1.25,1.75\).
- No asymptotic Gram entries were needed: \(\log 200=5.2983\le 20\).
- Two extra Gram constructions were added as checks: direct \(W\) at exact \(u=\log(k/m)\) with resonant tail, and the real-space trigamma reference.
- At \(N=500\), \(\delta^2\) is reported from the reference Gram matrix only (`d_i=n/a`, `d_d=n/a`).
- Task 5 was fitted on \(F_N\) as well, because \(\delta_N^2\) does not decay.
- Task 6 includes extra \(R\) values \(20,100,500\) besides the four required values \(10,50,200,1000\).
- The full \(W\) table in `out_wave.txt` has 233 rows.

FLAG lines, verbatim:

`FLAG: W(0) from zeta integral does not reach 8 digits vs closed form`

`FLAG: Task 4 cross-validation FAILS: |F_N - delta^2_ref|=8.460e-01 vs Gram W-error scale max|G_interp-G_ref|_W~1.236e-02 ratio=68.46`

`out_fgap.txt` contains no FLAG line.
