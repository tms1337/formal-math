/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

/-!
# Height-guided bound — an unconditional rearrangement

If a nonnegative "height" `hQ` obeys the quadratic scaling law `hQ = m^2 · hP`
(`hP > 0`) together with an upper bound `hQ ≤ (1+ε)·N + C`, then

  `m^2 ≤ ((1+ε)·N + C) / hP`.

This is Silverman VIII.9.3 stripped to pure real arithmetic.  It is a genuine
`theorem`: no `sorry`, no `axiom`, and NOT vacuous — `height_guided_bound_sat`
exhibits data satisfying every hypothesis, and the conclusion is a real bound.

It is deliberately NOT a statement about ECDLP: the finite-field obstruction in
`ShtukaHeight/Negative/NoFiniteFieldHeight.lean` shows the quadratic height this
lemma would consume does not exist over `𝔽_p`, so the lemma has no cryptographic
consequence.  It is kept only as the one honest, closed fragment of the summary.
-/

namespace ShtukaHeight

theorem height_guided_bound
    (hP hQ N C ε m : ℝ) (hPpos : 0 < hP)
    (hquad : hQ = m ^ 2 * hP)
    (hbound : hQ ≤ (1 + ε) * N + C) :
    m ^ 2 ≤ ((1 + ε) * N + C) / hP := by
  rw [le_div_iff₀ hPpos]
  calc m ^ 2 * hP = hQ := hquad.symm
    _ ≤ (1 + ε) * N + C := hbound

/-- Non-vacuity witness: the hypotheses of `height_guided_bound` are
simultaneously satisfiable (so the theorem is not vacuously true). -/
theorem height_guided_bound_sat :
    ∃ hP hQ N C ε m : ℝ, 0 < hP ∧ hQ = m ^ 2 * hP ∧ hQ ≤ (1 + ε) * N + C :=
  ⟨1, 0, 0, 0, 0, 0, by norm_num⟩

end ShtukaHeight
