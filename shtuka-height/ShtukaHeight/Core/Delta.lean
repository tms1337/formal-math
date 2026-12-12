/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The δ-index defect — the honest content of "abc ⟺ δ-index"

This file formalizes the *definitional* identity behind the slogan
"the abc inequality is equivalent to a bound on the δ-index".  It proves
NOTHING about abc as a universal statement: it shows only that, once `δ` is
*defined* as the logarithmic gap between a conductor-type quantity `c` and a
radical-type quantity `rad`, the per-instance abc inequality and the
per-instance δ-bound are the *same* real inequality read through `Real.log`.

Everything here is pure real/log/rpow algebra over abstract positive reals
`c rad : ℝ`.  No number theory, no abc, no `sorry`, no `axiom`.
-/

namespace ShtukaHeight

open Real

/-- The δ-index defect: the logarithmic gap between `c` and `rad`. -/
noncomputable def delta (c rad : ℝ) : ℝ := Real.log c - Real.log rad

/-- `δ` is the log of the quotient `c / rad`. -/
theorem delta_eq (c rad : ℝ) (hc : 0 < c) (hrad : 0 < rad) :
    delta c rad = Real.log (c / rad) := by
  unfold delta
  rw [Real.log_div hc.ne' hrad.ne']

/-- Pure rearrangement: `log c` splits as `log rad + δ`. -/
theorem log_c_decomp (c rad : ℝ) :
    Real.log c = Real.log rad + delta c rad := by
  unfold delta; ring

/-- The per-instance "abc ⟺ δ-index" equivalence, stated honestly as a
real-arithmetic `iff`.  For fixed `c, rad > 0` (here `1 ≤ rad`) and arbitrary
`ε C : ℝ`, the inequality `c ≤ e^C · rad^(1+ε)` holds exactly when the δ-index
defect satisfies `δ ≤ ε · log rad + C`.  Proved by taking `Real.log` of both
sides; nothing is lost in either direction. -/
theorem abc_iff_delta (c rad ε C : ℝ) (hc : 0 < c) (hrad : 1 ≤ rad) :
    (c ≤ Real.exp C * rad ^ (1 + ε)) ↔ (delta c rad ≤ ε * Real.log rad + C) := by
  have hrad0 : 0 < rad := lt_of_lt_of_le zero_lt_one hrad
  have hrpow : 0 < rad ^ (1 + ε) := Real.rpow_pos_of_pos hrad0 (1 + ε)
  have hrhs : 0 < Real.exp C * rad ^ (1 + ε) := mul_pos (Real.exp_pos C) hrpow
  rw [← Real.log_le_log_iff hc hrhs,
      Real.log_mul (Real.exp_pos C).ne' hrpow.ne',
      Real.log_exp, Real.log_rpow hrad0]
  unfold delta
  constructor <;> intro h <;> linarith

/-- Non-vacuity witness: the hypotheses of `abc_iff_delta` are simultaneously
satisfiable *and* the abc side can genuinely hold, so the equivalence is not
vacuously true. -/
theorem abc_iff_delta_sat :
    ∃ c rad ε C : ℝ, 0 < c ∧ 1 ≤ rad ∧ c ≤ Real.exp C * rad ^ (1 + ε) := by
  refine ⟨1, 1, 0, 0, by norm_num, le_refl 1, ?_⟩
  simp

end ShtukaHeight
