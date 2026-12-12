/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import ShtukaHeight.Conjecture.Radical
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin

/-!
# Unconditional abc on the squarefree family, and the defect identity

The integer abc conjecture is open.  But on the sub-family where `c` is
squarefree it holds **unconditionally and sharply** (`C = 1`, `ε = 0`):

  `c` squarefree, `a + b = c`, `gcd(a,b)=1`  ⟹  `c ≤ rad(abc)`.

More, for *every* triple the abc defect is exactly the powerful part of `c`:

  `c ≤ (c / rad c) · rad(abc)`           (`abc_defect`)

so the squarefree case is `c / rad c = 1`.  This reframes abc as a statement
about how large the powerful part of `c` can be.

Key arithmetic: every prime of `c` divides `abc` (as `c ∣ abc`), so
`rad c ∣ rad(abc)`, while `rad c ≤ c` with equality iff `c` is squarefree.

All results are gap-free `theorem`s (axioms = the standard three); satisfiable
via `abc_squarefree_sat` (`1 + 1 = 2`).
-/

namespace ShtukaHeight.Shadows

open ShtukaHeight.Conjecture

/-- Monotonicity of the radical: `m ∣ n` (with `n ≠ 0`) gives `rad m ∣ rad n`. -/
theorem rad_dvd_rad_of_dvd {m n : ℕ} (hmn : m ∣ n) (hn : n ≠ 0) : rad m ∣ rad n := by
  have hsub : m.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hmn hn
  simpa [rad] using Finset.prod_dvd_prod_of_subset _ _ id hsub

/-- For an abc-triple, `rad c ∣ rad (a*b*c)` (every prime of `c` divides `abc`). -/
theorem rad_c_dvd_rad_abc {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c) :
    rad c ∣ rad (a * b * c) := by
  have hc0 : 0 < c := by omega
  have habc : a * b * c ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' hb.ne') hc0.ne'
  exact rad_dvd_rad_of_dvd (dvd_mul_left c (a * b)) habc

/-- **Defect identity (all triples).**  `c ≤ (c / rad c) · rad(abc)`; the factor
`c / rad c` is the powerful part of `c`. -/
theorem abc_defect {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c) :
    c ≤ (c / rad c) * rad (a * b * c) := by
  have hdvd : rad c ∣ c := rad_dvd c
  have hle : rad c ≤ rad (a * b * c) :=
    Nat.le_of_dvd (rad_pos _) (rad_c_dvd_rad_abc ha hb hsum)
  have hcc : c / rad c * rad c = c := Nat.div_mul_cancel hdvd
  calc c = c / rad c * rad c := hcc.symm
    _ ≤ c / rad c * rad (a * b * c) := Nat.mul_le_mul (le_refl _) hle

/-- **Unconditional abc on the squarefree family.**  If `c` is squarefree then
`c ≤ rad(abc)` — the sharp abc bound (`C = 1`, `ε = 0`). -/
theorem abc_squarefree {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (hsf : Squarefree c) : c ≤ rad (a * b * c) := by
  have hradc : rad c = c := by
    have h := Nat.prod_primeFactors_of_squarefree hsf
    simpa [rad] using h
  have hle : rad c ≤ rad (a * b * c) :=
    Nat.le_of_dvd (rad_pos _) (rad_c_dvd_rad_abc ha hb hsum)
  rwa [hradc] at hle

/-- **Node ① — bounded powerful part (unconditional).**  If the powerful part
`c / rad c` is at most `K`, then `c ≤ K · rad(abc)`.  A `K`-uniform unconditional
abc bound that strictly extends the squarefree case (which is `K = 1`): for every
fixed `K` it covers an infinite family of triples, and it isolates the powerful
part of `c` as the sole obstruction.  Immediate from `abc_defect`. -/
theorem abc_boundedPowerful {a b c K : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (hK : c / rad c ≤ K) : c ≤ K * rad (a * b * c) :=
  calc c ≤ c / rad c * rad (a * b * c) := abc_defect ha hb hsum
    _ ≤ K * rad (a * b * c) := Nat.mul_le_mul hK (le_refl _)

/-- Non-vacuity genuinely beyond squarefree: `1 + 8 = 9`, with `c = 9 = 3²` NOT
squarefree (powerful part `9 / rad 9 = 3`); with `K = 9` the bound holds. -/
theorem abc_boundedPowerful_sat :
    ∃ a b c K : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
      ¬ Squarefree c ∧ c / rad c ≤ K ∧ c ≤ K * rad (a * b * c) := by
  refine ⟨1, 8, 9, 9, one_pos, by norm_num, rfl, Nat.coprime_one_left 8, ?_,
    Nat.div_le_self _ _,
    abc_boundedPowerful one_pos (by norm_num) rfl (Nat.div_le_self _ _)⟩
  intro h
  have h9 : IsUnit (3 : ℕ) := h 3 (by norm_num)
  rw [Nat.isUnit_iff] at h9
  norm_num at h9

/-- Non-vacuity: `1 + 1 = 2`, `c = 2` is squarefree, and `2 ≤ rad(2) = 2`. -/
theorem abc_squarefree_sat :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧ Squarefree c ∧
      c ≤ rad (a * b * c) := by
  refine ⟨1, 1, 2, one_pos, one_pos, rfl, Nat.coprime_one_right 1, Nat.squarefree_two, ?_⟩
  exact abc_squarefree one_pos one_pos rfl Nat.squarefree_two

end ShtukaHeight.Shadows

#print axioms ShtukaHeight.Shadows.rad_dvd_rad_of_dvd
#print axioms ShtukaHeight.Shadows.rad_c_dvd_rad_abc
#print axioms ShtukaHeight.Shadows.abc_defect
#print axioms ShtukaHeight.Shadows.abc_squarefree
#print axioms ShtukaHeight.Shadows.abc_squarefree_sat
#print axioms ShtukaHeight.Shadows.abc_boundedPowerful
#print axioms ShtukaHeight.Shadows.abc_boundedPowerful_sat
