# Primeville: a two-lane exercise sheet

The left lane is a story about a town and its shops. The right lane is the same thing in number theory and graph theory. Each exercise ends with a task; answers are at the end.

**The town.** Primeville has one shop for each prime p, and an item from shop p costs log p. A household's weekly basket is an integer n: buying 3 items from shop 2, 2 from shop 3 and 1 from shop 5 is n = 2³·3²·5 = 360.

---

## 1. Reading a receipt

| Story | Mathematics |
|---|---|
| A receipt shows the total spent, the cost of "one of each item bought", and what went on duplicates. | Walk length L(n) = log n. Support S(n) = log rad n. Excess E(n) = log(n / rad n). And L = S + E. |
| **Task:** for the basket 360, give all three numbers. | **Task:** compute L(360), S(360) and E(360) as logs of integers. |

## 2. Two households merge

| Story | Mathematics |
|---|---|
| Two households move in together and pool their baskets. The total spend is the sum of the two totals: nothing is gained or lost. | Merging is multiplication: L(ab) = L(a) + L(b) for a, b ≠ 0. This is energy conservation (Lean: `walkLen_mul`). |
| A careless clerk instead *adds the receipt numbers* as if they were baskets. Two empty baskets (1 and 1) come back as a loaf from shop 2. | Addition does not conserve energy: L(1 + 1) = log 2 ≠ 0 = L(1) + L(1) (Lean: `walkLen_add_ne`). |
| **Task:** find a second pair where the clerk's mistake creates spending, and one where it destroys spending. | **Task:** find a, b with L(a+b) > L(a) + L(b), and a, b with L(a+b) < L(a) + L(b). |

## 3. What both bought, what either needed

| Story | Mathematics |
|---|---|
| Two neighbours compare baskets. "What we both bought" is the overlap; "the smallest basket covering both" is the union. The overlap and the union together cost exactly what the two baskets cost. | gcd and lcm: L(gcd(a,b)) + L(lcm(a,b)) = L(a) + L(b) (Lean: `walkLen_gcd_add_lcm`). |
| **Task:** check this for baskets 12 and 18. | **Task:** verify log 6 + log 36 = log 12 + log 18. |

## 4. The one-of-each list and the extras

| Story | Mathematics |
|---|---|
| Every basket splits into a shopping list (one of each item) and the extras. Spending splits the same way. | n = rad n · (n / rad n), so L(n) = S(n) + L(n / rad n) (Lean: `walkLen_eq_support_add_excess`). |
| **Task:** split the basket 72 into list and extras. | **Task:** compute rad 72 and 72 / rad 72. |

## 5. The thrifty town

| Story | Mathematics |
|---|---|
| Each household visits shop p independently. The chance of buying at least j items there is p^(−js), where s measures how thrifty the town is. | The zeta distribution: P(v_p(n) ≥ j) = p^(−js), independent across primes. Its normalising constant is ζ(s). |
| Two households "have nothing in common" when no shop sold to both. | Two independent samples are coprime. |
| **Task:** what fraction of household pairs have nothing in common? Evaluate it at s = 1. | **Task:** show P(coprime) = ∏(1 − p^(−2s)) = 1/ζ(2s), and that at s = 1 it is 6/π² ≈ 0.61. |
| **Task:** two households' overlap basket is itself a basket. How thrifty does it look? | **Task:** show the gcd of two zeta(s) samples is a zeta(2s) sample. Hint: the minimum of two geometric variables with ratio q is geometric with ratio q². |

## 6. The club network

| Story | Mathematics |
|---|---|
| Households 1 to N form a network: two are linked if they ever shopped at the same shop. | The gcd graph G_N: n ~ m when gcd(n, m) > 1. It is a random intersection graph with primes as attributes. |
| Some households are loners. | Isolated vertices. |
| **Task:** for N = 20, list the loners. | **Task:** prove that the isolated vertices are exactly 1 and the primes in (N/2, N], and that everything else is one component. |

## 7. Neighbours on the street

| Story | Mathematics |
|---|---|
| Households live in numbered houses. Next-door neighbours never shop at the same shop. | gcd(n, n+1) = 1: consecutive integers are never adjacent. |
| Houses h apart share a shop with a fixed probability that depends only on h. | P(n ~ n+h) = 1 − φ(h)/h, because gcd(n, n+h) = gcd(n, h). |
| **Task:** how often do houses 2 apart, and houses 6 apart, share a shop? | **Task:** compute 1 − φ(h)/h for h = 2 and h = 6. |

## 8. Three flatmates

| Story | Mathematics |
|---|---|
| Three flatmates have a house rule: no two of them ever shop at the same shop, and the third's basket number is the sum of the other two. | Coprime triple a + b = c. |
| From outside, the flat's combined basket looks like one bigger household's basket, which visits shop p more often than an ordinary household does. | P(p \| abc) = 3/(p+1), with geometric multiplicity of ratio 1/p and independent primes. At p = 2 this is 1: one of a, b, c is always even. |
| **Task:** how often does the flat use shop 3? | **Task:** among the 8 pairs (a, b) mod 3 that are not both 0, count those with 3 \| abc, and get 3/4. |

## 9. Limit one per customer

| Story | Mathematics |
|---|---|
| Most shops let you buy as many as you like, each extra copy less likely by the same factor: a "bulk-friendly" shop. | Geometric local factor Σ q^k x^k. It is *bosonic*: log F has non-negative coefficients (Lean: `geometric_bosonic`). |
| One shop has a rule: **limit one per customer**. | The fermionic factor 1 + cx, with occupation 0 or 1. This is what the radical does to every shop. |
| **Task:** show that the "limit one" shop cannot be described as a bulk-friendly shop with non-negative "repeat rates". | **Task:** if k·a_k = Σ_{j≤k} c_j a_{k−j} with a = (1, c, 0, 0, …), show c₂ = −c² < 0 (Lean: `fermion_not_bosonic`). |

## 10. The rotating promotion

| Story | Mathematics |
|---|---|
| The town runs a rotating discount: an item's discount depends on its price and on the week, cycling like a dial. The auditor compares three normal weeks, four promotion weeks, and one double-promotion week. | Weights b(n) ≥ 0 with phase t·log n: F(t) = Σ b(n) n^(−σ) cos(t log n). |
| The auditor's rule: that combined budget is never negative, whatever the dial says. | 3F(0) + 4F(t) + F(2t) ≥ 0, from 3 + 4cos θ + cos 2θ = 2(1 + cos θ)² ≥ 0 (Lean: `mertens_nonneg`). This step proves the prime number theorem. |
| **Task:** find the dial setting where the rule is tight. | **Task:** show equality holds exactly at θ = π. |

## 11. An honest shop can still crash the ledger

| Story | Mathematics |
|---|---|
| A new shop at prime 2 is perfectly honest: every price weight is positive, and it trades independently of the other shops. It sells singles with weight 3 and never doubles. | The weight a(n) = 1 for odd n, 3 for n = 2·odd, 0 when 4 \| n. It is positive and multiplicative (Lean: `counterWeight_nonneg`, `counterWeight_mul`). |
| Yet at one "complex" exchange rate, the town's ledger total is exactly zero. | Z(s) = (1 + 3·2^(−s)) · Σ_{n odd} n^(−s) vanishes at s = log₂3 + iπ/log 2, where Re s ≈ 1.585 > 1 (Lean: `counter_factor_zero`). |
| **Task:** explain why honesty and independence are not enough, and what extra house rule would prevent the crash. | **Task:** check that 2^(−s) = −1/3 at that s. Then show that if log Z has non-negative coefficients, Z ≠ 0 wherever log Z converges. |

## 12. Planning the road network

| Story | Mathematics |
|---|---|
| The council wants roads where traffic never bottlenecks: from any district, cars spread out as fast as the road layout allows. | Ramanujan graphs: every nontrivial eigenvalue has \|λ\| ≤ 2√(d−1). This is the graph Riemann hypothesis. |
| Joining two good networks side by side keeps them good. Building a bigger town as a several-floor copy of a good one keeps the old routes, but the new floors may bottleneck. | Disjoint union keeps the property. A k-lift keeps the old spectrum; in the test it stayed Ramanujan in 18 of 30 random cases. |
| Building a "grid of towns" (each district of one town crossed with each district of another) always created a bottleneck in the stress test. | Cartesian product: eigenvalues λ + μ. Tensor product: eigenvalues λμ. |
| **Task:** show why the grid fails. | **Task:** for 3-regular G and 4-regular H, take λ = 3 and μ ≈ 2√3. Show 3 + 2√3 > 2√6, and 3·2√3 > 2√11 for the tensor product. |

## 13. The rowdy club with a calm treasurer

| Story | Mathematics |
|---|---|
| A club's ledger has negative entries about half the time; members are anything but "honest positive". Yet its swings never exceed a fixed limit. | Ramanujan's τ(n): it fails positivity (496 of 1000 values negative) and fails bosonic positivity, yet \|τ(p)\| ≤ 2p^(11/2) (Deligne). |
| The honest shops of exercise 11 crashed; this rowdy club never does. | The RH-type bound is independent of the local attributes in both directions. |
| **Task:** what does this say about proving "no bottleneck ever" from local good behaviour? | **Task:** explain why no combination of positivity, locality and bosonic positivity can imply the Ramanujan bound. Use exercises 11, 12 and this one. |

---

## Answers

1. L = log 360, S = log 30 (2·3·5), E = log 12.
2. Creating: 1 + 2 = 3 gives log 3 > log 1 + log 2. Destroying: 3 + 5 = 8 gives log 8 ≈ 2.08 < log 15 ≈ 2.71. (2 + 2 = 4 happens to balance exactly.) So addition can go either way.
3. gcd 6 and lcm 36: log 6 + log 36 = log 216 = log(12·18).
4. rad 72 = 6 and 72/6 = 12, so log 72 = log 6 + log 12.
5. Each shop independently fails to sell to both with probability 1 − p^(−2s), giving ∏(1 − p^(−2s)) = 1/ζ(2s); at s = 1 this is 6/π². For the overlap: v_p(gcd) = min of two geometrics with ratio p^(−s), which is geometric with ratio p^(−2s), so the overlap looks like a zeta(2s) household: twice as thrifty.
6. Loners for N = 20: 1, 11, 13, 17, 19. Proof: a prime p ≤ N/2 links to 2p, which links to 2; a composite n has a prime factor q ≤ √N ≤ N/2, so n links to q, and q links to 2q, which links to 2; a prime p > N/2 has no multiple other than itself in range.
7. h = 2: 1 − 1/2 = 1/2. h = 6: 1 − 2/6 = 2/3.
8. The 8 pairs are (0,1), (0,2), (1,0), (2,0), (1,1), (2,2), (1,2), (2,1). 3 \| a in two of them, 3 \| b in two, and 3 \| a+b in two ((1,2), (2,1)): 6 of 8, which is 3/4 = 3/(3+1).
9. k = 1 gives c₁ = c. k = 2 gives 2·0 = c₁·c + c₂, so c₂ = −c² < 0.
10. 2(1 + cos θ)² = 0 exactly when cos θ = −1, i.e. θ = π.
11. At s = log₂3 + iπ/log 2: 2^(−s) = 2^(−log₂3) · e^(−iπ) = (1/3)(−1). The fix: Z = exp(Σ b(n) n^(−s)) with b ≥ 0 is never zero where the sum converges, since an exponential is never 0. Positive weights alone do not give that.
12. 3 + 2√3 ≈ 6.46 > 2√6 ≈ 4.90, and 3·2√3 ≈ 10.39 > 2√11 ≈ 6.63.
13. Exercise 11 has positivity and locality but a zero where RH-type behaviour would forbid one. Exercise 12 shows every graph has positivity, locality and bosonic positivity, yet many are not Ramanujan. Exercise 13 lacks positivity and bosonic positivity yet satisfies the bound. So the bound is neither implied by these attributes nor dependent on them: it needs a different, global kind of positivity.
