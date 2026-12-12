import Mathlib

/-!
# Proximity of two nodes at the infinite place

`prox α x = -log |α - x|` is how close `x` is to `α` at the infinite place, the analogue of how long two
roads run together in the tree of a prime (the infinite place has no tree; its picture is the
hyperbolic plane). Roth's theorem says a rational node of height `log y` shares at most
`(2 + ε) log y` of its road with an algebraic irrational end.
-/

namespace ArithGraph

/-- Proximity of `x` to `α` at the infinite place. -/
noncomputable def prox (α x : ℝ) : ℝ := -Real.log |α - x|

/-- Roth's theorem in the language of the graph (statement only). -/
def RothGraph : Prop :=
  ∀ α : ℝ, IsAlgebraic ℚ α → Irrational α → ∀ ε > 0, ∃ H : ℝ, ∀ x y : ℤ, 0 < y →
    H ≤ Real.log y → prox α ((x : ℝ) / y) < (2 + ε) * Real.log y

theorem prox_lt_iff {α x y r : ℝ} (hy : 1 < y) (hne : α ≠ x) :
    prox α x < r * Real.log y ↔ y ^ (-r) < |α - x| := by
  have hd : 0 < |α - x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hy0 : 0 < y := by linarith
  rw [prox, ← Real.log_lt_log_iff (Real.rpow_pos_of_pos hy0 _) hd, Real.log_rpow hy0]
  constructor <;> intro h <;> linarith

theorem prox_nonneg_of_le_one {α x : ℝ} (hne : α ≠ x) (h : |α - x| ≤ 1) : 0 ≤ prox α x := by
  have hd : 0 < |α - x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [prox, neg_nonneg]
  exact Real.log_nonpos hd.le h

end ArithGraph
