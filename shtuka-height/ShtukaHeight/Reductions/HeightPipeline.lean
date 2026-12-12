/-
Copyright (c) 2026. Released under Apache 2.0.

One gap-free pipeline  (H) ──▶ AdelicData ──▶ abc.

This node assembles the reduction so that the day a height hypothesis is
supplied, abc follows mechanically, and it routes that implication through the
single-global-section object of `ProductFormulaObject.lean`.

`ProductFormulaRoute` is the open input: for every ε>0 a constant C such that
every coprime triple a+b=c carries a product-formula object (here a balanced
two-place section: one archimedean place, one aggregate finite place) whose
archimedean part bounds `log c` from below and whose non-archimedean part is
bounded by `(1+ε)·log rad(abc)+C`.  It is recorded as `def : Prop` — OPEN.

Two gap-free theorems bracket it:
  * `abc_of_productFormulaRoute`              : route  ⟹ abc.
  * `productFormulaRoute_of_heightHypothesis` : an encoding + (H) ⟹ route.
and the capstone `abc_of_heightHypothesis_viaPF` composes them.  Note the route
is WEAKER than the full `HeightHypothesis` (it constrains only the encoded
triples, not all of the carrier S) yet still suffices — a genuine tightening of
N1.  Axioms: the standard three.
-/
import ShtukaHeight.Reductions.ProductFormulaObject
import ShtukaHeight.Reductions.AbcFromH

namespace ShtukaHeight.Reductions

open ShtukaHeight.Conjecture Finset

/-- The balanced two-place section with archimedean value `P`: `val = (P, -P)`,
one archimedean place, product formula `P + (-P) = 0`.  Its `pos` and `neg` are
both `P`, so it realises exactly the squeeze `log c ≤ pos = neg ≤ bound`. -/
def balanced (P : ℝ) : AdelicData (Fin 2) where
  val := ![P, -P]
  arch := {0}
  pf := by simp [Fin.sum_univ_two]

@[simp] theorem balanced_pos (P : ℝ) : (balanced P).pos = P := by
  simp [balanced, AdelicData.pos, Finset.sum_singleton]

theorem balanced_neg (P : ℝ) : (balanced P).neg = P := by
  rw [← (balanced P).pos_eq_neg, balanced_pos]

/-- **Open input.**  The product-formula route to abc: for every ε>0 a constant
`C` with, for every coprime triple `a+b=c`, a product-formula object `D` whose
archimedean part bounds `log c` below and whose non-archimedean part obeys the
radical bound.  Carried as `def : Prop`; asserted nowhere.  Weaker than
`HeightHypothesis` (only the triples are constrained). -/
def ProductFormulaRoute : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      ∃ D : AdelicData (Fin 2),
        Real.log (c : ℝ) ≤ D.pos ∧
        D.neg ≤ (1 + ε) * Real.log (rad (a * b * c) : ℝ) + C

/-- **Route ⟹ abc.**  Each triple's product-formula object gives
`log c ≤ (1+ε)·log rad + C` by `logc_le_of_adelic`, which `exp_log_bridge`
exponentiates to the abc shape.  Gap-free. -/
theorem abc_of_productFormulaRoute (R : ProductFormulaRoute) : AbcConjecture := by
  intro ε hε
  obtain ⟨C, hC⟩ := R ε hε
  refine ⟨Real.exp C, ?_⟩
  intro a b c ha hb hsum hcop
  obtain ⟨D, harch, hfin⟩ := hC a b c ha hb hsum hcop
  have hbound : Real.log (c : ℝ) ≤ (1 + ε) * Real.log (rad (a * b * c) : ℝ) + C :=
    logc_le_of_adelic D (Real.log (c : ℝ)) (Real.log (rad (a * b * c) : ℝ)) ε C harch hfin
  have hcpos : 0 < (c : ℝ) := by
    have h : 0 < c := by omega
    exact_mod_cast h
  have hradpos : 0 < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  exact exp_log_bridge hcpos hradpos hbound

/-- **Encoding + (H) ⟹ route.**  From the height hypothesis on an encoding `E`
(whose height is `log c` and floor is `log rad`), build the balanced two-place
object per triple: its `pos = neg = log c`, the lower bound is an equality, and
the upper bound is exactly `(H)` read at the encoded point. -/
theorem productFormulaRoute_of_heightHypothesis (E : AbcEncoding)
    (H : HeightHypothesis E.h E.ρ) : ProductFormulaRoute := by
  intro ε hε
  obtain ⟨C, hC⟩ := H ε hε
  refine ⟨C, ?_⟩
  intro a b c ha hb hsum hcop
  refine ⟨balanced (Real.log (c : ℝ)), le_of_eq (balanced_pos _).symm, ?_⟩
  rw [balanced_neg]
  have key := hC (E.enc a b c)
  rw [E.height_eq a b c ha hb hsum hcop, E.floor_eq a b c ha hb hsum hcop] at key
  exact key

/-- **Capstone pipeline.**  An encoding + (H) ⟹ abc, routed through the
single-global-section product-formula object.  Conditional on `(H)`; gap-free. -/
theorem abc_of_heightHypothesis_viaPF (E : AbcEncoding)
    (H : HeightHypothesis E.h E.ρ) : AbcConjecture :=
  abc_of_productFormulaRoute (productFormulaRoute_of_heightHypothesis E H)

end ShtukaHeight.Reductions
