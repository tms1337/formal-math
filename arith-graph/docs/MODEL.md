# The attribute model: one formal frame for the graph dictionary

This note puts the concepts from the explainer (walks, lengths, excess, zeta, random graphs, connectivity) into one probability space. It then lists what that space makes easier. Every formula marked "checked" was compared against exact counts; the scripts are in the session scratchpad and are not part of the repository.

## 1. Objects

| Symbol | Definition | Old name |
|---|---|---|
| Ω | Exponent vectors v = (v_p) over primes p, with finitely many nonzero entries. An integer n is the vector v(n). | Integer = walk on the prime star |
| L(v) | Σ v_p log p = log n | `walkLen` |
| S(v) | Σ 1[v_p ≥ 1] log p = log rad n | `support` |
| E(v) | L − S = log(n / rad n) | excess, repeated-edge length |
| E_k(v) | Σ (v_p − k)⁺ log p | level-k excess (E_0 = L, E_1 = E) |
| μ_s | Product measure: v_p independent, P(v_p ≥ j) = p^(−js) | zeta distribution at s > 1 |
| G_N | Graph on {1, …, N}, n ~ m iff gcd(n, m) > 1 | Intersection graph with primes as attributes |

Basic identity: E_{μ_s}[e^(−tL)] = ζ(s + t)/ζ(s). So μ_s is the Gibbs measure for energy L at inverse temperature s, with partition function ζ(s). This is the primon gas, whose Hagedorn point is s = 1.

## 2. Bridge principle

**Additive functionals split over primes.** If F(v) = Σ_p f_p(v_p), then every cumulant of F under μ_s is the sum over p of the cumulants of f_p. The same holds for natural density on integers, in the limit s → 1⁺, whenever the per-prime sums converge.

The quantitative form of the bridge is the Kubilius model: on n ≤ x, the joint law of (v_p(n))_{p ≤ y} is within total-variation distance ≪ exp(−u log u (1 + o(1))) + x^(−1+ε) of the independent model, where u = log x / log y (Tenenbaum, "Crible d'Ératosthène et modèle de Kubilius", 1999, as restated in later papers; the exact form of his Théorème 1 is not checked here).

Every exact statement below is the bridge principle plus one local computation at each prime.

## 3. Results in this frame

| # | Statement | One-line reason | Status |
|---|---|---|---|
| R1 | Density of n with n/rad n = d is 6/(π² d ψ(rad d)), where ψ(r) = ∏_{p\|r}(p+1). | Residue at s = 1 of the Euler product. | checked to 6 digits; known (OEIS A181799) |
| R2 | E[E_k] = Σ_p log p / (p^k (p − 1)). | P(v_p ≥ j) = p^(−j). | checked |
| R3 | Cov(E(n), E(n+h)) = Σ_p C_p(h). C_p = −(log p/(p(p−1)))² if p² ∤ h; otherwise a positive local term set by v_p(h). | Different primes are independent by CRT; p² ∤ h makes the two exponents disjoint. | checked for h ∈ {1, 2, 4, 8, 9, 12, 16, 18, 36}, error < 0.1%; closed form not found in a short search |
| R4 | **Triple law.** For coprime a + b = c: P(p \| abc) = 3/(p+1), and the multiplicity is geometric with ratio 1/p, independently over p. So abc is a Kubilius integer with presence 3/(p+1) instead of 1/p. At p = 2 the presence is 1, which is the classical fact that one of a, b, c is even. | Local count: (a, b) mod p not both 0 gives p² − 1 pairs, of which 3(p − 1) put p into exactly one of a, b, c. | checked for p ≤ 13 on 1.8M triples; the density 3/(p+1) is stated on M. Wedd's abc web page; the full model (geometric multiplicity, independence across primes) was not found in a short search |
| R5 | Mean total excess of a coprime triple is 3 Σ log p/(p² − 1) = −3ζ′(2)/ζ(2) ≈ 1.71. | R4, then R2 with presence 3/(p+1). | checked; not found in a short search |
| R6 | Tail: P(E > t) = e^(−t + o(t)); the same holds for the triple total. | The exponential moment E[e^(θE)] is finite iff θ < 1. | checked |
| R7 | In G_N: components are one giant component, the vertex 1, and the primes in (N/2, N]. | p ≤ N/2 is joined to 2p, which is joined to 2; a composite has a factor ≤ √N. | proved; known (OEIS A297616) |
| R8 | In G_N: P(n ~ n+h) = 1 − φ(h)/h. The degree of n is N(1 − φ(n)/n) + o(N). | gcd(n, n+h) = gcd(n, h). | elementary |
| R9 | Under μ_s: two vertices are non-adjacent with probability 1/ζ(2s). | Each prime fails independently with probability p^(−2s). | known (zeta-law literature) |
| R10 | Run sums Σ_{n<k≤n+m} E(k) have variance of order √m, not m (hyperuniform). | Each prime is periodic; only primes near √m contribute noise. | checked to m = 65536; known for the squarefree indicator |

## 4. Equivalences between theories

| This frame | Other theory | Transfer |
|---|---|---|
| μ_s and L | Primon gas (statistical mechanics; Julia 1990, Spector 1990) | ζ is the partition function; s = 1 is the Hagedorn point. |
| v(n) on n ≤ x | Kubilius model (probabilistic number theory) | Exact up to exp(−u log u (1+o(1))) + x^(−1+ε). |
| Normalised large edge lengths log p / log n | Cycle lengths of a random permutation; Poisson–Dirichlet(1) | "n is prime" (≈ 1/log n) corresponds to "the permutation is one cycle" (= 1/n). |
| G_N | Random intersection graph (the graph itself: Corso 2004) | Degree distribution = distribution of φ(n)/n, which is continuous (Schoenberg 1928). |
| Graph zeta of a finite graph | Ihara zeta | Graph RH ⇔ Ramanujan graph (Sunada 1986). |
| Excess along runs | Point processes, quasicrystals | √m variance ⇔ hyperuniformity; pure-point diffraction of k-free integers. |
| abc triple | Kubilius integer with presence 3/(p+1) (R4) | The abc heuristic becomes a tail estimate for one random integer. |

## 5. Heuristics and proof techniques it gives

1. **Product of local densities.** Compute any density by the independent model, one prime at a time. It is reliable when only small primes matter. It fails exactly when large primes matter, which is the parity barrier: the model cannot see whether the number of large attributes is even or odd.
2. **Coprimality is a reweighting.** Conditioning on gcd = 1 multiplies each prime's presence by a fixed local factor. For a coprime triple the factor is p/(p+1) per variable, which is R4. Expectations then follow with no sieve.
3. **Sign rule for correlations.** Shifted correlations of excess-type functions are negative unless the shift carries the same square factors; the sign is read from v_p(h).
4. **abc as a tail estimate.** About X² triples have c ≤ X. A violation needs triple excess ≳ (2 + ε) log X. The e^(−t) tail then predicts X^(−ε) violations per scale, summing to a finite total.
5. **Variance comes from moduli near the window.** For any sieve-type count on a window of length m, fluctuations come only from moduli near m (for squares, primes near √m).

## 6. Not reached

- The worst-case statements (abc, RH) are not consequences of this frame. It describes typical behaviour and tails, while those conjectures concern every instance.
- The triple law R4 is exact for the local densities. The independence across all primes at once still needs the standard sieve error terms, which the frame does not supply.
