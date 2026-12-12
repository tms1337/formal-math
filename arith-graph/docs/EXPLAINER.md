# The arithmetic graph dictionary

The dictionary is a way of reading number theory as geometry on a graph. Natural numbers are nodes, each prime is an edge with a length, and statements about heights, zeros and approximation become statements about walks, lengths and spectra. It translates nine results tied to Levent Alpöge into this language, but it proves none of the nine. The only theorems proved here are small bridges between the graph language and standard mathematics.

This is an analogy. No actual graph or operator whose spectrum is the set of zeros of the Riemann zeta function is known for the rationals.

## The concepts

| concept | formal object (Lean name or math) | intuitive picture | classical name |
|---|---|---|---|
| number | a natural number `n ≠ 0` | a node, reached by a walk from `1` | integer |
| prime | an edge of length `log p` | one road direction, with a length | prime number |
| infinite place | one extra direction | a further road, besides the primes | archimedean absolute value |
| walk of `n` | `walkLen n` | `v_p(n)` steps along each prime edge `p` | prime factorisation |
| height | `walkLen n = Real.log n` | total length of the walk | logarithmic height `log n` |
| support | `support n`, `rad n` | the same walk with each prime counted once | `log rad(n)` |
| closing up | `walkLen_eq_log` | every walk ends where the number says it does | product formula |
| local tree | the `(p+1)`-regular tree at each prime `p` (math only) | the roads out of a point at the prime `p` | Bruhat-Tits tree of `PGL₂(ℚ_p)` |
| proximity | `prox α x = -Real.log |α - x|` | how close `x` is to `α`; at a prime, how long the roads to `α` and to `x` run together in its tree | Weil-function / local height term |
| closed cycle | primitive closed cycle (math only) | a loop that is not a repeat of a shorter loop | prime (as in Ihara zeta) |
| zeta | `1 / det(1 - A_s)`, weight `e^(-s·length)` (math only) | a count of closed cycles with a length penalty | Riemann zeta / Ihara zeta |
| zeros | `StripRH`, `TrivialCoverRamanujan` | the spectrum of the graph | non-trivial zeros of zeta |
| closed walks | `closedWalks G k`, `trace_adjMatrix_pow` | closed walks counted by a matrix trace | trace formula (finite shadow) |
| linear recurrence | `fibM`, `fib_eq_walks` | a walk count in a two-node graph | Fibonacci numbers |
| number field | a finite cover (math only) | several sheets over the base graph | finite extension of `ℚ` |
| Frobenius | a Haar-random permutation of the sheets (math only) | how a prime shuffles the sheets | Chebotarev density |
| zeta distribution | `P(n) = n^(-β)/ζ(β) = e^(-β·length)/Z` | length is minus log probability | Dirichlet series with a probability reading |
| Ramanujan cover | spectrum on `Re s = 1/2` (math only) | every cover has the best possible spectral gap | GRH / ERH |
| Vojta inequality | proximity + curvature-length ≤ ε·length + cover cost + C (math only) | the metric version of the same bound | Vojta's conjecture |

The thesis of the dictionary: the multiplicative graph, seen through addition, looks random to first order, with an explicit error term. The spectral flavour says the error is controlled because every cover is Ramanujan. The metric flavour says it is controlled by the Vojta-type inequality above.

## The Lean nodes

All Lean code is in `ArithGraph/`, inside `namespace ArithGraph`. Fourteen nodes are proved and pass all three checks (compile, axioms, tests); this section describes the first seven, and the five added facts are summarised in the tables below. `NineFacts` and `AllNine` are open leaves: a statement left as `sorry` on purpose. `Audit/STATUS.md` has one row per declaration.

### Walk (proved)

File: `ArithGraph/L0_Prelude/Walk.lean`.

```lean
noncomputable def walkLen (n : ℕ) : ℝ := ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p

noncomputable def support (n : ℕ) : ℝ := ∑ p ∈ n.primeFactors, Real.log p

def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem walkLen_eq_log {n : ℕ} (hn : n ≠ 0) : walkLen n = Real.log n

theorem support_eq_log_rad (n : ℕ) : support n = Real.log (rad n)

theorem support_le_walkLen (n : ℕ) : support n ≤ walkLen n

theorem one_le_rad (n : ℕ) : 1 ≤ rad n
```

The walk of `n` takes `v_p(n)` steps of length `log p` along each prime edge, so its total length is `log n`. Counting each prime once gives `log rad(n)`, which is never longer.

Why it is in the tree: it is the base of the dictionary. It turns "height" and "radical" into "walk length" and "support length", which is the form in which abc is stated.

### Trace (proved)

File: `ArithGraph/L0_Prelude/Trace.lean`.

```lean
def closedWalks {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : ℕ :=
  ∑ v : V, Fintype.card {p : G.Walk v v // p.length = k}

theorem trace_adjMatrix_pow {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : Matrix.trace (G.adjMatrix ℕ ^ k) = closedWalks G k
```

In a finite graph, the trace of the `k`-th power of the adjacency matrix counts closed walks of length `k`. This is the finite-graph version of the explicit formula: a sum over closed walks equals a sum over the spectrum.

Why it is in the tree: it is the simplest case of "primes are closed cycles, zeros are spectrum". Only finite graphs are covered.

### FibWalk (proved)

File: `ArithGraph/L0_Prelude/FibWalk.lean`.

```lean
def fibM : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

theorem fibM_pow_succ (n : ℕ) : fibM ^ (n + 1) =
    !![(Nat.fib (n + 2) : ℤ), Nat.fib (n + 1); Nat.fib (n + 1), Nat.fib n]

theorem fib_eq_walks (n : ℕ) : (fibM ^ n) 0 1 = (Nat.fib n : ℤ)
```

The number of walks of length `n` from node `0` to node `1` in a two-node graph is the Fibonacci number `fib n`.

Why it is in the tree: it is a small worked example that a linear recurrence is a walk count. This is the idea behind reading a rational generating function as a determinant of a graph.

### Proximity (proved, plus one statement-only definition)

File: `ArithGraph/L1_Abstractions/Proximity.lean`.

```lean
noncomputable def prox (α x : ℝ) : ℝ := -Real.log |α - x|

def RothGraph : Prop :=
  ∀ α : ℝ, IsAlgebraic ℚ α → Irrational α → ∀ ε > 0, ∃ H : ℝ, ∀ x y : ℤ, 0 < y →
    H ≤ Real.log y → prox α ((x : ℝ) / y) < (2 + ε) * Real.log y

theorem prox_lt_iff {α x y r : ℝ} (hy : 1 < y) (hne : α ≠ x) :
    prox α x < r * Real.log y ↔ y ^ (-r) < |α - x|

theorem prox_nonneg_of_le_one {α x : ℝ} (hne : α ≠ x) (h : |α - x| ≤ 1) : 0 ≤ prox α x
```

Proximity is large when `x` is close to `α`. `prox_lt_iff` converts a bound on proximity into the familiar bound `|α - x| > y^(-r)`. `RothGraph` is Roth's theorem written as: a rational node of height `log y` shares at most `(2 + ε) log y` of its road with an algebraic irrational end, once `log y` is large.

Why it is in the tree: it is the metric side of the dictionary. Status: the two lemmas are proved. `RothGraph` is only a definition (a `Prop`). Nothing proves it, and it is not the effective version. It only says that some bound `H` exists.

### Spectral (proved)

File: `ArithGraph/L1_Abstractions/Spectral.lean`.

```lean
def StripRH : Prop := ∀ s : ℂ, 0 < s.re → s ≠ 1 → riemannZeta s = 0 → s.re = 1 / 2

def TrivialCoverRamanujan : Prop := ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * riemannZeta s) ∧
    (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

theorem stripRH_of_riemannHypothesis : RiemannHypothesis → StripRH

theorem stripRH_of_trivialCover : TrivialCoverRamanujan → StripRH
```

`StripRH` says every zero of `ζ` with positive real part, other than at `s = 1`, lies on the line `Re s = 1/2`. `TrivialCoverRamanujan` is the statement about the trivial cover `F = ℚ`: an entire function `Z` equal to `(s - 1) ζ(s)` on `Re s > 1`, with all zeros in `Re s > 0` on the line. The two theorems show that Mathlib's `RiemannHypothesis` implies `StripRH`, and that `TrivialCoverRamanujan` implies `StripRH` (by the identity theorem, since `(s - 1) ζ(s)` is analytic off `s = 1`).

Why it is in the tree: it is the spectral side, with "Ramanujan" meaning "zeros on the line". Status: the implications are proved. `StripRH` itself is not proved: it is the Riemann hypothesis, open for `ζ`.

### AbcGraph (proved)

File: `ArithGraph/L4_Routes/AbcGraph.lean`. Statements as pinned by `Tests/AbcGraphTest.lean`.

```lean
AbcGraph = ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    walkLen c ≤ (1 + ε) * support (a * b * c) + C

AbcClassical = ∀ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε)

tower (h + 1) x = 2 ^ tower h x      -- and tower 0 x = x

AbcTowerForm = ∀ n : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ (tower 3 (12 * n + 90) : ℝ) * (rad (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))

abcGraph_iff_classical : AbcGraph ↔ AbcClassical
abcGraph_of_towerForm : AbcTowerForm → AbcGraph
abc_epsilon_zero_false : ¬ ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    walkLen c ≤ (1 + 0) * support (a * b * c) + 0
```

The graph form of abc says the walk of `c = a + b` is at most `(1 + ε)` times the support of the walk of `abc`, plus a constant. The first theorem says this is the same as the classical abc statement. The second says a version with an explicit tower-of-exponentials constant implies it. The third shows the constant `C` cannot be dropped, since `1 + 8 = 9` is a counterexample at `ε = 0`.

Why it is in the tree: it is the first non-trivial use of the `Walk` node, and it covers the abc part of result 1. Status: the three theorems are proved. They are an equivalence and implications, not a proof of abc itself. The tower-form hypothesis `AbcTowerForm` is a stated assumption and nothing here proves it.

### Dictionary (proved)

File: `ArithGraph/L6_Top/Dictionary.lean`. `dictionary` is the conjunction of every proved bridge:

```lean
(∀ {n : ℕ}, n ≠ 0 → walkLen n = Real.log n) ∧
(∀ n : ℕ, support n ≤ walkLen n) ∧
(AbcGraph ↔ AbcClassical) ∧
(AbcTowerForm → AbcGraph) ∧
(∀ {α x y r : ℝ}, 1 < y → α ≠ x → (prox α x < r * Real.log y ↔ y ^ (-r) < |α - x|)) ∧
(RiemannHypothesis → StripRH) ∧
(TrivialCoverRamanujan → StripRH) ∧
(∀ n : ℕ, (fibM ^ n) 0 1 = (Nat.fib n : ℤ))
```

It collects the bridges into one statement so that the whole dictionary can be checked with one axiom audit. Status: proved. It leaves out `trace_adjMatrix_pow`, which is proved in its own node.

### NineFacts (open leaf)

File: `ArithGraph/L6_Top/NineFacts.lean`:

```lean
NineFactsEncoded = (StripRH ∧ AbcGraph ∧ RothGraph)
nineFacts_encoded : NineFactsEncoded
```

This packages the three results that have a graph statement as a single `Prop`. The plan marks it `"open": true`, meaning it is a statement-only leaf. Status: OPEN. `nineFacts_encoded` is `sorry` on purpose: proving it would prove RH in the strip, abc and Roth's bound. The audit lists it as OPEN and never counts it as proved.

## The nine results

| # | result | its form in the graph world | encoded in Lean? | status of the result itself |
|---|---|---|---|---|
| 0 | RH/GRH for Dirichlet L-functions (released Nov 2026) | every cover (here Dirichlet characters) has its spectrum on `Re s = 1/2` | `StripRH`, `TrivialCoverRamanujan` in node Spectral, for `ζ` only | machine-checked in Lean, as reported (not rechecked here) |
| 1 | abc over number fields, with Szpiro | `walkLen c ≤ (1 + ε) · support(abc) + C` | `AbcGraph` in node AbcGraph, for `ℚ` only; bridge to classical abc proved | claimed, statement only |
| 2 | effective Roth and subspace theorem | proximity of a rational node to an algebraic end is at most `(2 + ε) · length` | `RothGraph` in node Proximity, ineffective and for `ℝ` only | claimed, statement only |
| 3 | effective Mordell and Shafarevich | the rational nodes of a curve of genus ≥ 2 lie in one ball of the height | node Mordell: `MordellGraphFor`; proved for x⁴ + y⁴ = 1 (ball of radius 0, via FLT 4) and false for the line x + y = 1 | claimed, statement only |
| 4 | Vojta and Bombieri-Lang | proximity + curvature-length ≤ ε · length + cover cost + C | node Vojta: `VojtaP1` on P¹ minus {0, 1, ∞}, proved equivalent to `AbcGraph` | claimed, statement only |
| 5 | effective Zilber-Pink for mixed Shimura varieties | special (torsion) points on a curve in 𝔾ₘ² are finite unless the curve is special | node ZilberPink: `LangGm2` stated; proved for x + y = 1 (exactly the sixth-root pairs) | claimed, statement only |
| 6 | candidate definition of absolute shtuki | the operator `A_s` whose spectrum is the zeros (my stand-in; the real definition is withheld) | node Shtuka: `HilbertPolya` ⇒ `StripRH` proved; finite graphs: u-coefficient of det(1 − uA) is −trace A = 0 | definition (candidate), proofs withheld |
| 7 | new proof of ERH, Artin and Dedekind | every cover is Ramanujan, with `ζ` of each cover the determinant of its graph | `TrivialCoverRamanujan` only for `F = ℚ`; the rest not yet | claimed, statement only |
| 8 | Skolem decidability | the zeros of a walk count (M^k)ᵢⱼ are a finite set plus arithmetic progressions | node Skolem: `SkolemGraph` stated (Skolem–Mahler–Lech shape, not decidability); proved for order 1 and for Fibonacci | claimed, statement only |

The numbering 1 to 8 is the order of the 8 Dec 2026 list. Proofs and key definitions of items 1 to 8 are withheld, so the "form in the graph world" column is my reading of the statements and not something the author has confirmed. Rows 5, 6 and 8 are encoded through stand-ins (a single line in 𝔾ₘ², a Hilbert–Pólya operator, the Skolem–Mahler–Lech shape); the general statements of the archive are not restated here.

## What is proved and what is only analogy

Proved in Lean (axioms: `propext`, `Classical.choice`, `Quot.sound`, per `tdp/state.json`):
- The walk of `n` has length `log n`, its support is `log rad(n)`, and the support is at most the length (Walk).
- Trace of `A^k` counts closed walks of length `k` in a finite graph (Trace).
- `(fibM ^ n) 0 1 = Nat.fib n` (FibWalk).
- `prox α x < r * log y` is equivalent to `y^(-r) < |α - x|`, and proximity is nonnegative within distance 1 (Proximity).
- `RiemannHypothesis → StripRH` and `TrivialCoverRamanujan → StripRH` (Spectral).
- Graph abc is equivalent to classical abc, the tower form implies it, and it fails at `ε = 0, C = 0` because of `1 + 8 = 9` (AbcGraph).
- All of these bridges as one theorem, `dictionary` (Dictionary).

- Northcott over ℚ: a ball of finite height radius holds finitely many rationals (Height).
- Every rational point of x⁴ + y⁴ = 1 has height 0, so there are finitely many; the line x + y = 1 has no such ball (Mordell).
- Vojta on P¹ minus {0, 1, ∞} is equivalent to graph abc (Vojta).
- The torsion points of 𝔾ₘ² on x + y = 1 are finite: the two sixth-root pairs (ZilberPink).
- A self-adjoint operator carrying the zeros gives `StripRH`; for a finite graph the u-coefficient of det(1 − uA) is 0 (Shtuka).
- An order-1 recurrence vanishes iff u₀ = 0 or c = 0; the Fibonacci walk count vanishes only at k = 0 (Skolem).
- All of these as one theorem, `dictionary_five` (DictionaryFive).

Open on purpose: `nineFacts_encoded : StripRH ∧ AbcGraph ∧ RothGraph` (NineFacts) and `allNine_encoded : StripRH ∧ AbcGraph ∧ RothGraph ∧ VojtaP1 ∧ LangGm2 ∧ HilbertPolya ∧ SkolemGraph` (AllNine). Of these, `LangGm2` and `SkolemGraph` are known theorems that are not proved here; the others are open problems or claimed results.

Not proved anywhere in this project:
- None of the nine results. `StripRH`, `AbcGraph`, `RothGraph` are definitions or hypotheses.
- Result 0 is reported as checked in Lean elsewhere. That proof is not part of this project.

Analogy only (no formal object exists):
- Each prime as a `(p+1)`-regular Bruhat-Tits tree, joined with the infinite place.
- Primes as primitive closed cycles, and zeta as `1/det(1 - A_s)`.
- Number fields as finite covers, Frobenius as a Haar-random permutation.
- The zeta distribution reading `length = -log probability`.
- A graph or operator for `ℚ` whose spectrum is the zeros of `ζ`: none is known.
- The Vojta-type metric inequality as a theorem on this graph.
