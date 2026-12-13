# Which operations keep which physical attributes

This note is a companion to MODEL.md. A **state** is a weight a(n) ≥ 0 with partition function Z(s) = Σ a(n) n^(−s). For graphs, the state is the Ihara zeta function. An operation **keeps** an attribute if, whenever its inputs have the attribute, so does its output.

## Attributes

| Code | Definition | Physics |
|---|---|---|
| P | a(n) ≥ 0 | Positive Boltzmann weights |
| X | a is multiplicative (Z has an Euler product) | Extensive: independent modes |
| K | log Z has non-negative coefficients | Positive cluster expansion ("bosonic") |
| E | The operation conserves L = log n exactly, alone or together with a partner map | Energy conservation |
| R | Graphs only: Ramanujan (the graph Riemann hypothesis) | Optimal spectral gap |

## Implications (proved)

1. **P alone gives three laws:** log Z is convex (Hölder); the first singularity sits on the real axis (Landau); and |Z(σ+it)| ≤ Z(σ) (unitarity).
2. **K gives a zero-free region (Lee–Yang type).** Z = exp(convergent series), so Z ≠ 0 wherever log Z converges absolutely.
3. **P and X together do not give zero-freeness.** Take Z = (1 + 3·2^(−s)) · ζ(s)(1 − 2^(−s)). It is positive and multiplicative, yet vanishes at s = log₂3 + iπ/log 2, inside the half-plane of absolute convergence.
4. **K gives the 3-4-1 inequality.** For real b ≥ 0, log|Z(σ)³ Z(σ+it)⁴ Z(σ+2it)| = Σ b(n) n^(−σ) · 2(1 + cos(t log n))² ≥ 0. This is the step that proves the prime number theorem. Checked numerically for ζ²(s)ζ(2s).
5. **For graphs, P, X and K hold for every graph.** The Ihara zeta has an Euler product over prime cycles, and log Z = Σ N_m u^m / m with N_m ≥ 0. R does not follow: many graphs are not Ramanujan.

## Number side

The independence test checks whether "2 divides" and "3 divides" are independent under the operation's output law (ratio 1 means independent), for inputs drawn from the zeta distribution at s = 2.

| Operation | P | X | K | E | Evidence |
|---|---|---|---|---|---|
| Product of independent samples (Dirichlet convolution) | ✓ | ✓ | ✓ | ✓ L(mn) = L(m) + L(n) | Z multiplies |
| gcd of two samples | ✓ | ✓ (ratio 1.000) | ✓ | ✓ jointly with lcm: L(gcd) + L(lcm) = L(a) + L(b) | gcd of two zeta(s) samples is zeta(2s) |
| lcm of two samples | ✓ | ✓ | ✓ for geometric inputs | ✓ jointly with gcd | local log-coefficients ≥ 0 |
| Excess map n ↦ n/rad n | ✓ | ✓ | ✓ for geometric inputs | ✓ jointly with rad | local log-coefficients ≥ 0 |
| Radical n ↦ rad n | ✓ | ✓ | **✗** | ✓ jointly with excess | log(1 + cx) has −c²/2 at x²: rad is fermionisation (occupation 0 or 1) |
| Pointwise product a·b | ✓ | ✓ | **✗** in 863 / 2000 random pairs | — | |
| Möbius inversion μ * a | **✗** (μ * δ = μ) | ✓ | **✗** (ζ(2s)/ζ(s) is Liouville's λ) | — | |
| Shift n ↦ n + 1 | ✓ | **✗** ratio 0.235 | ✗ | ✗ | |
| Sum a + b of independent samples | ✓ | **✗** ratio 0.387 | ✗ | ✗ | |
| Collatz map | ✓ | **✗** ratio 0.308 | ✗ | ✗ | |

## Graph side

For every graph, P, X and K hold automatically. The stress test used 30 random Ramanujan graphs (3-regular, 120 vertices, and 4-regular, 60 vertices), whose spectra come close to the bound.

| Operation | Ihara zeta factorises over the inputs? | Lengths of prime cycles preserved? | R kept: small graphs | R kept: stress test |
|---|---|---|---|---|
| Disjoint union | ✓ Z = Z_G · Z_H | ✓ | ✓ | 26/30. The misses come from a second component that was not itself Ramanujan; with both Ramanujan, R is kept (the spectrum is the union). |
| k-lift (cover) | ✓ Z_G divides the cover's zeta; the old spectrum is kept (checked) | ✓ local isometry | ✓ | 18/30. The new eigenvalues are random; Marcus–Spielman–Srivastava give existence of good 2-lifts. |
| Cartesian product | ✗ | lengths add across coordinates | ✓ | **0/30** |
| Tensor product | ✗ | lengths shared | ✗ | **0/30** |
| Line graph | ✗ | ✗ | ✓ | **0/30** |
| Complement | ✗ | ✗ | ✓ | 30/30, uninformative: the degree jumps to n − 4 and the bound grows to about 2√n |

## Reading

- **The attributes form a hierarchy.** P is enough for the cheap laws: convexity, causality, unitarity. K is needed for zero-free regions and the 3-4-1 inequality. R is implied by none of P, X, K, E: every graph has P, X and K, yet R varies.
- **Operations split cleanly.** Multiplicative-type operations (product, gcd, lcm, excess, covers, union) keep locality (X) and energy (E). Additive-type operations (shift, sum, Collatz) break both.
- **The bosonic attribute K is fragile even among local operations.** The radical (fermionisation), the pointwise product and Möbius inversion all break it.
- **Physical positivity reaches the line Re s = 1, not Re s = 1/2.** For ζ, P, X and K give the 3-4-1 inequality and hence the prime number theorem. In the graph world, where everything is computable, the RH-type attribute R is independent of all of them. RH-strength statements need a further positivity that is not local (Weil positivity).

## The sealed prediction

Before the tests, a prediction was written to the session scratchpad with SHA-256 `2a7ebbdc8a1634ea67a4d7f70bb66025fe047a428354513003eeec67828abfc0`. It said: operations acting prime by prime with non-negative local weights keep all physical attributes; additive operations fall outside; covers and Hecke operators are inside; open problems sit where an additive operation meets the multiplicative gas.

| Part of the prediction | Outcome |
|---|---|
| Additive operations break locality and conservation | Confirmed (shift, sum, Collatz) |
| Prime-by-prime with positive weights keeps everything | **Partly wrong.** It keeps P, X and E, but the radical and the pointwise product break K. |
| Covers keep everything | **Partly wrong.** They keep P, X, K and E, but R only 18/30. |
| Hecke operators | Not tested |
