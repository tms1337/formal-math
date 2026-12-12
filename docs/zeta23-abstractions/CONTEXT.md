# Zeta23 — the abstraction layer, the theorem matrix, and the layered plan

Status: context document produced by executing Steps 0–4 of `PROMPT.md` in read-only mode against the tree at
commit `16a5ce4`. Nothing in `zeta23/` was changed. File:line references point into `zeta23/`.
Source of the external "h2" discussion: **not available** (the linked chat could not be fetched; see §4).
Everything here was read off the Lean sources; where a claim is an inference rather than a definition, it says so.

## 0. The one-paragraph picture

Every headline theorem has the shape

    ∀ ε > 0, ∃ T₀, ∀ T ≥ T₀,   (c − ε) · N(T, 2T)  ≤  X(T, 2T)

with N counted *with multiplicity* and X ∈ {N₀* (distinct, on line), N₀ˢ (simple, on line), N_d (distinct)}.
The proof is always the same machine: build a real symmetric d×d Gram matrix G whose entries are
Σ_ρ m_ρ φ̂(γ_ρ−τ_k) φ̂(γ_ρ−τ_l) over the zeros ("zero side"); rewrite G by the explicit formula as an integral
against a density ν_X = (Γ-term) + (prime sum) ("prime side"); compute two moments of G on the prime side,
tr Ĝ ≈ N and ‖Ĝ‖_F² ≈ κ·N; and feed them into a linear-algebra certificate (rank–trace inequality with a
parameter c) that converts the two moments into a lower bound on the number of simple (c = 2) or distinct
(c = 3) zeros. **The constant c of the theorem is a function of κ alone**: 2 − κ for simple/on-line and
(3 − κ)/2 for distinct. Everything that differs between the 23 theorems — which function (ζ, L(s,χ), ξ′, Hardy's
W), which window (flat, Montgomery–Taylor, quartic), which count — enters only through κ, the seam, and the
hypothesis bundle that is discharged.

## 1. Abstractions (formal · intuition · why)

### A1. `ZeroConfig` — the arithmetic-free zero side
- **Formal.** `Zeta23.ZeroConfig` (`Zeta23/Defs.lean:120`): `carrier : Set ℂ` of distinct points,
  `mult : ℂ → ℕ` with `1 ≤ mult` on the carrier, `strip : 0 ≤ Re ρ ≤ 1`, invariance under
  `reflect ρ = 1 − conj ρ` with equal multiplicity, `finite_window`. Counting functions on it:
  `N`, `Nd`, `N0`, `N0star`, `N0s`, `Ns` (`Defs.lean:146–161`); Gram matrix `Z.Gz P T` (`Defs.lean:304`).
- **Intuition.** A locally finite multiset in the strip, symmetric about the critical line. No ζ, no primes.
- **Why.** The paper says (after prop:zeroside) the counting inequalities "contain no arithmetic". Making
  the zero side a structure is what lets ζ, every L(s,χ), ξ′ and Hardy's W share `ZeroSide/`, `Tail/`,
  `Assembly/` verbatim. Instances: `zetaZeros` (`Statement.lean`), the L-instance (`ThmE/Statement.lean`),
  `xiDerivZeros`, `wZeros` (`XiPrime/Statement.lean:102, 349`).

### A2. Counting functionals and the ε-form; dyadic → cumulative
- **Formal.** ε-form as above; `Assembly.dyadic`, `Zeta23.cumulative_of_dyadic` (`Main.lean`) turn a dyadic
  statement for any interval-additive count into the cumulative one, using only N(0,T) → ∞ (from H-RvM).
  The λ→1⁻ wrappers `Assembly.eps_form_twoThirds / _half / _threeQuarters` and `eps_form_sup_half`
  (`Assembly.lean`, used in `FinalMult.lean`) turn "for every λ < 1, constant H(λ)" into "sup_λ H(λ)".
- **Intuition.** liminf ≥ c is "for every slack ε, eventually". Cumulative = sum of dyadic blocks.
- **Why.** Halves the number of distinct proofs (every `_cumulative` theorem is one wrapper call), and the
  wrapper is `ZeroConfig`-generic.

### A3. `Params` — window, taper, grid; height-indexed families
- **Formal.** `Params := ⟨ϱ, lam, w⟩` with `Params.Valid` (`Defs.lean:186, 193`); derived
  `L T = λ·log(T/2π)`, `X = e^L`, grid `τ_k = T + k·2π/L`, `d = ⌊LT/2π⌋`, taper
  `φ(u) = ϱ((L/2 − |u|)/w)`, `φ̂`, the taper constants `a`, `b` (`Defs.lean:204–258`). A **height-indexed
  family** `Pf : ℝ → Params` (`XiPrime/Statement.lean` §4) lets the window profile depend on T; the optimal
  profile is `ThmD.vStar λ s = cos(√2 λ s)` with constant `ThmD.cStar` (`ThmD/Functional.lean`).
- **Intuition.** λ is the bandwidth (how long the Dirichlet polynomial is, X = T^λ-ish); ϱ is a smooth ramp
  so φ̂ decays; the grid is one test function per expected zero.
- **Why.** The whole prime side is a calculation in these parameters; the constant κ(λ) = 1/λ + λ/3 for the
  flat window (`kfun`, `FinalMult.lean`) and κ = 1/c*_λ for the optimal window are properties of the
  window alone. Theorem D = Theorems B/C with a different `Pf`.

### A4. The two faces of G and the two unit systems
- **Formal.** Zero side `Z.Gz P T`; prime side `P.Gp T` with entries `Gentry k l = ∫ φ̂(τ−τ_k)φ̂(τ−τ_l) ν_X`
  (`Defs.lean:271–304`); bridge `GzGp.Gz_eq_W` + hypothesis `hGzGp : ∀ᶠ T, Z.Gz P T = P.Gp T`
  (`Hypotheses/GzGp.lean`, consumed by `Assembly.thmA_abstract`, `Assembly.lean:1286`). Units:
  `P.tilde = G/L` (Weyl/Cauchy–Schwarz step), `P.hat = G/(aL²)` (rank–trace step) (`Defs.lean:286, 290`).
- **Intuition.** One matrix, two formulas: the zeros see a Gram matrix of vectors v_ρ = (φ̂(γ_ρ−τ_k))_k; the
  primes see an integral you can actually compute.
- **Why.** The explicit formula is used *once*, as this equality of matrices. The rank–trace lemma is not
  scale-invariant (paper, after prop:zeroside-rank), so the hat units are load-bearing.

### A5. Hypothesis bundles (the trust-boundary pattern)
- **Formal.** `PaperInputs Z` = {`EF : ExplicitFormulaPaper Z`, `RvM : RiemannVonMangoldt Z`,
  `cheb : ChebyshevMertens`, `MV : ∃ C, MVHilbert C`, `Gamma : GammaFacts`} (`Hypotheses.lean:147`);
  `PaperInputsChi κ q c Z` adds `chebq`, uses `GammaFactsChi κ q` (`ThmE/Hypotheses.lean:127`);
  ξ′ uses `CoeffFamily.Hyps`, `XiEF`, `XiTraceTransfer` (`XiPrime/Statement.lean:158, 204, 217`).
- **Intuition.** "Axioms" as fields of a `Prop` structure: the headline theorem takes `(H : PaperInputs Z)`,
  and later files prove `H` from Mathlib, so `#print axioms` never changes.
- **Why.** It is what allows parallel work: a producer proves a bundle, a consumer assumes it; the
  interface is one `structure`. The pattern is already used at every layer (`BlockInputs`, `TailInputs`,
  `TracesBounds`, `CoeffMoments`, `GzMoments`).

### A6. Zero-side block structure and the rank–trace inequality with parameter c
- **Formal.** `ZeroBlockData ι d` (`ZeroSide.lean:161`): index set of zeros with involution σ (reflection),
  multiplicities m, vectors v. `blockP c`, `blockQ c` (`ZeroSide.lean:460, 463`): the on-line part is PSD of
  rank ≤ s₁+s₂ and trace ≤ N_on; the off-line part is Hermitian with positive index ≤ p. Output
  `Assembly.BlockInputs Z P T` (`Assembly/Inputs.lean:42`). Linear algebra: `RHLinalg.rank_trace_ineq*`
  (`LinAlg/RankTrace.lean`): for P ⪰ 0 of rank ≤ r, Q Hermitian with n₊(Q) ≤ b, any c > 0,
  ‖P+Q‖_F² ≥ c·tr P − (c²/4)·r + 2c·tr Q − c²·b. Multiplicity-aware form: `ZeroSide/RankTraceMult.lean`,
  `ZeroSide/Mult.lean` (c = 2 ⇒ s₁; c = 3 ⇒ 2·N_d); tightness `ZeroSide/TightMult.lean`.
- **Intuition.** On-line zeros contribute rank-one PSD pieces with weight m_ρ; off-line zeros come in
  reflected pairs and contribute indefinite 2×2 blocks. A matrix with large trace but small Frobenius norm
  must have many eigenvalues near 1, hence many on-line simple zeros.
- **Why.** This is the only place where "simple" and "distinct" are distinguished: by the parameter c
  (c = 2 counts multiplicity-1 atoms, c = 3 counts distinct atoms). Theorem A (N₀*) uses the Cauchy–Schwarz
  count instead but ends at the same constant because N₀* ≥ N₀ˢ.

### A7. The prime side = two moments and the constant κ
- **Formal.** `TracesBounds P aT trG trG2 Ncnt` (`PrimeSideTemp.lean:81`): tr G̃ = aLN(1+o(1)),
  tr G̃² = main term(1+o(1)), ratio F(λ₁)N. Generic form: `CoeffMoments Z Pf F κ`
  (`XiPrime/Statement.lean:236`): (1−δ)N ≤ tr M̂ ≤ (1+δ)N and ‖M̂‖_F² ≤ (κ+δ)N eventually.
- **Intuition.** First moment = "there are N zeros" (Riemann–von Mangoldt through the explicit formula);
  second moment = how much the Gram vectors overlap; κ = 1 would mean orthogonal (all simple, all on the
  line); κ(1) = 4/3 is what the flat window delivers for ζ.
- **Why.** κ is the *only* number the certificate consumes. Lowering κ (better window, Theorem D) or
  computing it for another family (ξ′: κ ≈ 1.1416 flat, ≈ 1.1314 quartic) is the entire content of a new
  theorem. For ξ′ the moments are computed for a *fixed-coefficient* prime-side matrix and transferred to
  the zero side by `XiTraceTransfer` + `XiEF`, giving `GzMoments` (`XiPrime/Assembly.gzMoments_of_transfer`).

### A8. The certificate and the sup-over-windows wrapper
- **Formal.** `Assembly.count_certificate` (`Assembly/Certificate.lean:39`) and
  `count_certificate_c3` (`Assembly/CertificateC3.lean:33`): seam inequality h0 + tail smallness + moments
  (htrace, hfrob) ⇒ `∀ ε>0, ∃T₀, ∀T≥T₀, (2 − κ − ε)·N ≤ lower T` (c = 3 version: (3 − κ)/2). Then
  `eps_form_sup_*` over λ → 1⁻, or the optimal-window constant directly (`ThmD/Limit.lean`, `ThmD/Mult.lean`).
- **Intuition.** Pure real arithmetic once the moments are in; "lower" is any count that satisfies the seam
  inequality, so the same lemma serves N₀*, N₀ˢ, N_d.
- **Why.** Family-independent and window-independent. This is the reusable core of the "proving system".

### A9. The seam — from a Mathlib function to a `ZeroConfig`
- **Formal.** `ZetaSeam` (`Statement.lean`), `LSeam` (`ThmE/Statement.lean`), `XiDerivSeam`, `WSeam`
  (`XiPrime/Statement.lean:93, 338`): zeros lie in the open strip, `analyticOrderAt` is the multiplicity,
  reflection symmetry with multiplicity, local finiteness; plus H-RvM for the instance
  (`Zeta23.RvM.*`, `ThmE/RvMChi.lean`, `XiPrime/ZeroCount/*`).
- **Intuition.** The only lines that mention `riemannZeta`, `DirichletCharacter.LFunction`, `xiDeriv`.
- **Why.** Isolates the Mathlib-facing analytic work (functional equation, argument principle, Backlund)
  from the method; adding a new family = writing a new seam + a new coefficient family.

### A10. Coefficient families and (H1)–(H3)
- **Formal.** `CoeffFamily := ⟨c : ℝ → ℕ → ℂ, D : ℝ → ℝ⟩` (`XiPrime/Statement.lean:145`), hypotheses
  `CoeffFamily.Hyps F` (`:158`): `c_one : c T 1 = 0`;
  **(H1)** Σ_{N≤x} ‖c_N‖/√N ≤ C√x·l(T); **(H2)** Σ_{N≤x} ‖c_N‖² ≤ C·x·l(T)²;
  **(H3)** Σ_{N≤e^y} ‖c_N‖²/N = l²∫₀^{y/l} D + o(l²) uniformly in y ≤ l; `D` continuous, ≥ 0 on [0,1].
  All constants uniform in T; ranges 2 ≤ x ≤ e^{l(T)}. Instances: ζ is c ≡ −Λ with D(s) = s (stated in the
  docstring; the ζ development predates the structure and does not literally go through it), ξ′ is
  `xiCoeffFamily` (c_N = C(N; L_T), D = D₁), Hardy's W is `wCoeffFamily` (real parameter ½l, same D₁).
- **Intuition.** The prime side only ever sees the Dirichlet-polynomial coefficients of −F′/F (truncated
  at X) through three sums: an L¹-type bound (H1), an L²-type bound (H2), and a weighted-L² *asymptotic*
  with a density profile D (H3). D is what determines κ for a given window.
- **Why.** This is the abstraction that makes "8 + RH-type results in one system" a precise statement:
  **a theorem of the class = a `ZeroConfig` + a `CoeffFamily` with `Hyps` + an explicit formula for that
  pair + a window; the constant is 2 − κ(D, window) and (3 − κ)/2.** See §4 for what is and is not yet
  family-independent in the tree.

## 2. Every theorem as a variation

Row = (F family, W window, X count & c, R range). κ determines the constant: simple/on-line 2 − κ,
distinct (3 − κ)/2. Checks: κ_flat(1) = 4/3 ⇒ 2/3, 5/6. κ_MT = 1/c*₁ = 1.32750 ⇒ 0.67250, 0.83625.
ξ′ flat: 0.85838 ⇒ κ = 1.14162 ⇒ distinct 0.92919 ✓. ξ′ quartic: 0.86864 ⇒ κ = 1.13136 ⇒ 0.93432 ✓.

| # | Challenge theorem | F | W | X, c | R | Lean proof | bundle discharged by |
|---|---|---|---|---|---|---|---|
| 1 | `two_thirds_on_critical_line` | ζ | flat, λ→1⁻ | N₀*, CS (A) | dyadic | `thmA₀` (`Final.lean`) | `PaperInputs zetaZeroConfig` from `WeilEF`, `RvM`, `Chebyshev`, `MV`, `GammaFacts` |
| 2 | `…_cumulative` | ζ | flat | N₀* | cumul. | `thmA₀_cumulative` | wrapper A2 |
| 3 | `two_thirds_simple_on_critical_line` | ζ | flat | N₀ˢ, c=2 | dyadic | `thmB₀_mult` (`FinalMult.lean`) | same + `Assembly/SeamMult.seamA_mult2` |
| 4 | `…_cumulative` | ζ | flat | N₀ˢ | cumul. | `thmB₀_mult_cumulative` | wrapper |
| 5 | `five_sixths_distinct` | ζ | flat | N_d, c=3 | dyadic | `thmC₀_mult` | `seamA_mult3`, `count_certificate_c3` |
| 6 | `…_cumulative` | ζ | flat | N_d | cumul. | `thmC₀_mult_cumulative` | wrapper |
| 7 | `montgomery_taylor_on_critical_line` | ζ | v* (MT) | N₀* | dyadic | `ThmD.thmD₀` (`ThmD/Final.lean`) | `ThmD/Traces`, `ThmD/Window`, `ThmD/Functional` |
| 8 | `montgomery_taylor_simple_…_mult` | ζ | v* | N₀ˢ, c=2 | dyadic | `ThmD.thmD₀_simple_mult` (`ThmD/Mult.lean`) | + `ZeroSideD` |
| 9 | `…_mult_cumulative` | ζ | v* | N₀ˢ | cumul. | `thmD₀_simple_mult_cumulative` | wrapper |
| 10 | `montgomery_taylor_distinct_mult` | ζ | v* | N_d, c=3 | dyadic | `thmD₀_dist_mult` | c=3 certificate |
| 11 | `…_cumulative` | ζ | v* | N_d | cumul. | `thmD₀_dist_mult_cumulative` | wrapper |
| 12 | `dirichlet_two_thirds_on_critical_line` | L(s,χ), χ primitive, q>1 | flat | N₀* | dyadic | `ThmE.thmE_A₀` | `PaperInputsChi κ q χ` from `ThmE/*Chi` files |
| 13 | `dirichlet_two_thirds_simple_…` | L(s,χ) | flat | N₀ˢ, c=2 | dyadic | `ThmE.thmE_B₀_mult` | + `ThmE/Mult` |
| 14 | `dirichlet_five_sixths_distinct` | L(s,χ) | flat | N_d, c=3 | dyadic | `ThmE.thmE_C₀_mult` | |
| 15 | `dirichlet_montgomery_taylor_on_critical_line` | L(s,χ) | v* | N₀* | dyadic | `ThmDE.thmE_D₀` | `ThmDE/Traces`, `ThmDE/ZeroSide` |
| 16 | `dirichlet_montgomery_taylor_simple_…_mult` | L(s,χ) | v* | N₀ˢ, c=2 | dyadic | `ThmDE.thmE_D₀_simple_mult` | |
| 17 | `dirichlet_montgomery_taylor_distinct_mult` | L(s,χ) | v* | N_d, c=3 | dyadic | `ThmDE.thmE_D₀_dist_mult` | |
| X1 | `xiPrime_zeros_in_open_critical_strip` | ξ′ | — | seam fact | — | `xiDerivZerosInStrip_holds` | `XiPrime/ExplicitFormula/ZeroFree` |
| X2 | `xiPrime_over_xi_re_pos` | ξ′ | — | seam fact | — | same file | |
| X3 | `xiPrime_simple_zeros_on_critical_line` (0.85838 / 0.92919) | ξ′ | flat | N₀ˢ c=2 & N_d c=3 | dyadic | `XiPrime.xiDeriv_simple_on_line` | `CoeffFamily.Hyps xiCoeffFamily` (`Coeff/*`), `XiEF`, `XiTraceTransfer`, `CertFlat` |
| X4 | `…_cumulative` | ξ′ | flat | both | cumul. | `…_cumulative` | wrapper |
| X5 | `…_quartic` (0.86864 / 0.93432) | ξ′ | quartic v | both | dyadic | `…_quartic_std` | `QuarticWindow/*`, `CertQuartic` |
| X6 | `…_quartic_cumulative` | ξ′ | quartic | both | cumul. | | wrapper |
| W | (no challenge file) `hardyW_simple_on_line` | W = ζ′ + L₂ζ | flat | both | dyadic | `XiPrime/Final.lean` | `wCoeffFamily`, `WSeam` |

Dyadic-only rows 12–17 are dyadic in the challenge; the cumulative wrapper applies verbatim if wanted.

**Observation (inference, to be verified in Step 4).** Rows 1–17 do not go through `CoeffFamily`; the ζ and
L(s,χ) prime sides are computed directly (`PrimeSideA/B`, `ThmE/PrimeSideChi`, `ThmD/Traces`, `ThmDE/Traces`),
with the character χ entering via `CoeffOK`/`CoeffUnimodular` (`ThmE/Hypotheses.lean`) — a weaker,
χ-specific precursor of (H1)–(H3). Re-deriving rows 1–17 through the `CoeffFamily` route is exactly the
"one system" goal, and would make ζ, L(s,χ), ξ′ and W four instances of one pipeline.

## 3. Architecture: layers for parallel work

Target library `Zeta23/Generic/` (new; nothing existing is modified until Step 4 is approved). Each layer
exposes one interface structure; a work package is one module; packages in the same layer are independent.

```
L0  LinAlg            RHLinalg.*  (exists: Zeta23/LinAlg/)                                   reuse
L1  ZeroSide          ZeroBlockData, BlockInputs, TailInputs over ZeroConfig (exists)         reuse
L2  Window            Generic/Window/{Profile,Flat,Cosine,Quartic}.lean
                        interface: WindowProfile v, κ(D, v, λ) := cWin D λ v, admissibility
L3  CoeffFamily       Generic/Coeff/{Family,Hyps,Moments}.lean
                        interface: CoeffFamily, CoeffFamily.Hyps (H1–H3), CoeffMoments Z Pf F κ
                        content: (H1)–(H3) + window ⇒ CoeffMoments  (family-independent prime side)
L4  Transfer+EF       Generic/Interfaces/{EF,Transfer}.lean
                        interface: EF Z Pf F (entrywise explicit formula with error), Transfer Z Pf F
                        content: EF + Transfer + CoeffMoments ⇒ GzMoments  (exists for ξ′: gzMoments_of_transfer)
L5  Certificate       Assembly.count_certificate, count_certificate_c3, eps_form_sup_*  (exists)  reuse
L6  Instances         Generic/Instances/{Zeta,Dirichlet,XiPrime,HardyW}/{Seam,Coeff,EF,Transfer}.lean
                        each: seam ⇒ ZeroConfig + RvM; coefficient family; proofs of H1–H3; EF; Transfer
L7  Headlines         Generic/Headlines/{Zeta,Dirichlet,XiPrime}.lean — the 23 statements, each a
                        one-line instantiation; byte-identical to Challenge*.lean, bridged in Solution*.lean
```

Dependency DAG: L0 → L1 → L5; L2 → L3 → L4 → L5; L6.* → L7 (each instance depends on L1–L5 only).
Parallelizable packages (first wave, no inter-dependencies): L2.Flat, L2.Cosine, L2.Quartic;
L3.Moments (given L2 interface); L6.Zeta.Coeff (prove H1–H3 for c ≡ −Λ from `ChebyshevMertens`: (H2) is
`cheb1d` weakened by a log; (H3) with D(s) = s is `cheb2a/2b`); L6.Dirichlet.Coeff (from
`ChebyshevMertensCoprime`); L6.Zeta.EF (restate `WeilEF` entrywise as `EF`); L6.Dirichlet.EF.
Second wave: L4 generic transfer (ξ′'s `Transfer/Abstract.lean` is already family-free, A–E); L7.

Rules: ≤ 400 lines per module; `sorry` only in `Generic/Interfaces/*.lean` and only during development,
tracked in a `SORRIES.md`; every interface docstring carries the paper label; `lake build
Zeta23.Generic.<Module>` must succeed per package; no edits to the trusted files.

## 4. H2 — partial discussion

**Statement (verbatim from `CoeffFamily.Hyps`, `XiPrime/Statement.lean:164–165`).**
∃ C T₀, ∀ T ≥ T₀, ∀ x ∈ [2, e^{l(T)}]:  Σ_{N ≤ x} ‖c_N^{(T)}‖² ≤ C · x · l(T)².

**What it is.** The T-uniform mean-square (Parseval-type) bound on the coefficient family. The factor
l(T)² is the right scale for ξ′: C(N; L_T) carries a log-sized parameter (|Λ⋆(T)| ≥ l/2,
`Coeff/Upper.lean:262–275`), so coefficients are genuinely of size ~ l. For ζ, c_N = −Λ(N) and the classical
bound is Σ Λ(n)² ≪ x log x (`ChebyshevMertens.cheb1d`), which is (H2) with an extra factor 1/l to spare —
so ζ satisfies (H2) trivially, and (H2) is the lossy, family-independent version of cheb1d.

**Where it is consumed (grep `.H2`):** `XiPrime/PrimeSide/Concrete.lean:144` (the concrete prime-side
moments), `XiPrime/Transfer.lean:888` (the re-expansion errors, in the graded form (H2)_r of
`Transfer/Inputs.lean:65`, `Transfer/InputsW.lean:42`); produced in `Coeff/Upper.lean:275` and
`Coeff/ReexpansionGen.lean:230`. It is an *upper bound* input only: it controls off-diagonal and tail
pieces of ‖M̂‖_F²; the *value* of κ comes from (H3) (the diagonal law with density D) and the window.

**What "the class of theorems based on H2" means here (inference).** Given a `ZeroConfig` Z with H-RvM, a
coefficient family F with (H1)–(H3), a window family Pf, an entrywise explicit formula `EF Z Pf F` and a
transfer `Transfer Z Pf F`, the tree already yields `GzMoments Z Pf κ` with κ = cWin(D, λ, v)
(`XiPrime/Assembly.gzMoments_of_transfer`) and from it both headline proportions (`simple_bound_of_gzMoments`,
`dist_bound_of_gzMoments`). So **everything from the moments down is family-independent today**; what
is family-specific is (i) the seam, (ii) the proofs of (H1)–(H3) for the chosen c_N, (iii) the explicit
formula and transfer for that F. For ζ and L(s,χ), (ii) is a few lines over `ChebyshevMertens` /
`ChebyshevMertensCoprime`; (iii) is a restatement of `WeilEF` / `ThmE/EFLitChi` in the entrywise shape of
`XiEF` (ζ has no transfer step: coefficients do not depend on T, so `Transfer` is trivially the identity).

**Open questions (not resolved here).**
1. Is the range x ≤ e^{l(T)} in (H1)/(H2) enough for the Montgomery–Taylor window at λ = 1 (X = e^{λ l} with
   λ → 1), or does the generic L3 need λ ≤ 1 − η with a sup at the end as in `eps_form_sup_*`?
2. (H3) is stated with o(l²) and no rate; `count_certificate` needs only δ-eventually bounds, so no rate is
   needed — confirm that the Theorem-D window (`ThmD/Limit.lean`) also needs none.
3. Does the ζ second moment through (H1)–(H3) with D(s) = s reproduce exactly κ(λ) = 1/λ + λ/3
   (`kfun`), i.e. is `cWin (fun s => s) λ vFlat = kfun λ`? This is the consistency check that validates the
   generic route against rows 1–6 before any new proof is written.
4. The external "h2" notes (the shared chat) could not be loaded; if they define h2 differently (e.g. as a
   hypothesis on the window or on the zero side rather than on coefficients), §4 must be re-aligned to
   them before Step 4 starts.
