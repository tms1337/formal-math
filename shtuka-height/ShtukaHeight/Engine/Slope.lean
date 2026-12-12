/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The slope (weighted-mediant) inequality

Given finitely many pieces indexed by a nonempty `Finset s`, each with a positive
rank `r i > 0` and a real degree `d i`, the *total slope*

  `(∑ i, d i) / (∑ i, r i)`

lies between the minimum and the maximum of the per-piece slopes `d i / r i`.
This is the elementary arithmetic heart of the Harder–Narasimhan slope
inequality: a weighted-mediant inequality for real numbers.

We prove the two clean, provable bounds in the satisfiable "witness constant"
form (which is equivalent to the `max`/`min` statement but avoids having to
construct the extremal slope):

* `slope_le_max`: if every piece satisfies `d i ≤ M * r i`, then the total
  slope is `≤ M`;
* `min_le_slope`: if every piece satisfies `m * r i ≤ d i`, then the total
  slope is `≥ m`.

Both are genuine `theorem`s — no `sorry`, no `axiom`, and NOT vacuous:
`slope_le_max_sat` / `min_le_slope_sat` exhibit concrete data satisfying every
hypothesis.  As a corollary we package them with the genuine extremal slopes
(`Finset.max'` / `Finset.min'`) in `slope_mem_Icc`, so the headline statement
"the total slope lies between the smallest and largest piece-slopes" is proved
outright.
-/

namespace ShtukaHeight.Engine

open Finset

variable {ι : Type*} {s : Finset ι} {r d : ι → ℝ}

/-- **Upper (max) slope bound.**  If every piece has positive rank and
`d i ≤ M * r i`, then the total slope `(∑ d)/(∑ r)` is at most `M`.
With `M = ⨆ i, d i / r i` this is the `slope ≤ max` half of the mediant
inequality. -/
theorem slope_le_max {M : ℝ} (hne : s.Nonempty)
    (hr : ∀ i ∈ s, 0 < r i) (hbd : ∀ i ∈ s, d i ≤ M * r i) :
    (∑ i ∈ s, d i) / (∑ i ∈ s, r i) ≤ M := by
  have hsum : 0 < ∑ i ∈ s, r i := Finset.sum_pos hr hne
  rw [div_le_iff₀ hsum, Finset.mul_sum]
  exact Finset.sum_le_sum hbd

/-- **Lower (min) slope bound.**  If every piece has positive rank and
`m * r i ≤ d i`, then the total slope `(∑ d)/(∑ r)` is at least `m`.
With `m = ⨅ i, d i / r i` this is the `min ≤ slope` half of the mediant
inequality. -/
theorem min_le_slope {m : ℝ} (hne : s.Nonempty)
    (hr : ∀ i ∈ s, 0 < r i) (hbd : ∀ i ∈ s, m * r i ≤ d i) :
    m ≤ (∑ i ∈ s, d i) / (∑ i ∈ s, r i) := by
  have hsum : 0 < ∑ i ∈ s, r i := Finset.sum_pos hr hne
  rw [le_div_iff₀ hsum, Finset.mul_sum]
  exact Finset.sum_le_sum hbd

/-- Non-vacuity witness for `slope_le_max`: two pieces of ranks `1,2` and
degrees `1,2`, with `M = 3`; every hypothesis holds. -/
theorem slope_le_max_sat :
    ∃ (s : Finset (Fin 2)) (r d : Fin 2 → ℝ) (M : ℝ),
      s.Nonempty ∧ (∀ i ∈ s, 0 < r i) ∧ (∀ i ∈ s, d i ≤ M * r i) ∧
      (∑ i ∈ s, d i) / (∑ i ∈ s, r i) ≤ M := by
  have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hr : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < (![1, 2] : Fin 2 → ℝ) i := by
    intro i _; fin_cases i <;> norm_num
  have hbd : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      (![1, 2] : Fin 2 → ℝ) i ≤ 3 * (![1, 2] : Fin 2 → ℝ) i := by
    intro i _; fin_cases i <;> norm_num
  exact ⟨Finset.univ, ![1, 2], ![1, 2], 3, hne, hr, hbd, slope_le_max hne hr hbd⟩

/-- Non-vacuity witness for `min_le_slope`: two pieces of ranks `1,2` and
degrees `1,2`, with `m = 0`; every hypothesis holds. -/
theorem min_le_slope_sat :
    ∃ (s : Finset (Fin 2)) (r d : Fin 2 → ℝ) (m : ℝ),
      s.Nonempty ∧ (∀ i ∈ s, 0 < r i) ∧ (∀ i ∈ s, m * r i ≤ d i) ∧
      m ≤ (∑ i ∈ s, d i) / (∑ i ∈ s, r i) := by
  have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hr : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < (![1, 2] : Fin 2 → ℝ) i := by
    intro i _; fin_cases i <;> norm_num
  have hbd : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      (0 : ℝ) * (![1, 2] : Fin 2 → ℝ) i ≤ (![1, 2] : Fin 2 → ℝ) i := by
    intro i _; fin_cases i <;> norm_num
  exact ⟨Finset.univ, ![1, 2], ![1, 2], 0, hne, hr, hbd, min_le_slope hne hr hbd⟩

/-- **Headline mediant inequality.**  The total slope lies in the closed
interval between the smallest and the largest per-piece slope `d i / r i`
taken over the nonempty family `s`.  (`max'`/`min'` are the genuine extremal
slopes, so this is the literal "between min and max" statement, not merely the
constant-bound form.) -/
theorem slope_mem_Icc (hne : s.Nonempty) (hr : ∀ i ∈ s, 0 < r i) :
    (∑ i ∈ s, d i) / (∑ i ∈ s, r i) ∈
      Set.Icc ((s.image (fun i => d i / r i)).min' (hne.image _))
              ((s.image (fun i => d i / r i)).max' (hne.image _)) := by
  set m := (s.image (fun i => d i / r i)).min' (hne.image _) with hm
  set M := (s.image (fun i => d i / r i)).max' (hne.image _) with hM
  have hslopes : ∀ i ∈ s, d i / r i ∈ s.image (fun i => d i / r i) := by
    intro i hi; exact Finset.mem_image_of_mem _ hi
  constructor
  · -- m ≤ slope : each piece has m * r i ≤ d i
    refine min_le_slope hne hr (fun i hi => ?_)
    have hmle : m ≤ d i / r i :=
      Finset.min'_le _ _ (hslopes i hi)
    rw [← le_div_iff₀ (hr i hi)]
    exact hmle
  · -- slope ≤ M : each piece has d i ≤ M * r i
    refine slope_le_max hne hr (fun i hi => ?_)
    have hleM : d i / r i ≤ M :=
      Finset.le_max' _ _ (hslopes i hi)
    rw [← div_le_iff₀ (hr i hi)]
    exact hleM

end ShtukaHeight.Engine

#print axioms ShtukaHeight.Engine.slope_le_max
#print axioms ShtukaHeight.Engine.min_le_slope
#print axioms ShtukaHeight.Engine.slope_le_max_sat
#print axioms ShtukaHeight.Engine.min_le_slope_sat
#print axioms ShtukaHeight.Engine.slope_mem_Icc
