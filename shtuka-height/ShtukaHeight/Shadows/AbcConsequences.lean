/-
Copyright (c) 2026. Released under Apache 2.0.

Easy conditional shadows of abc (hence of (H)).

Each theorem here takes `AbcConjecture` as an explicit hypothesis and derives a
genuine, gap-free consequence.  They are deliberately overlapping: `abc_radical_sq`
and `abc_radical_cube` are the same step at ε = 1 and ε = 2, which is why the
parameterized core `abc_pow_bound` is extracted and both are one-liners on top of
it.  `abc_triple_product` reuses the core and an elementary cubing.

Nothing here is unconditional — `abc` rides as a hypothesis throughout, so these
are conditional on abc (= shadow 1 of (H)).  Axioms: the standard three.
-/
import Mathlib
import ShtukaHeight.Conjecture.Statements

namespace ShtukaHeight.Shadows

open ShtukaHeight.Conjecture

/-- **Shared abstraction.**  abc evaluated at the integer exponent `ε = n` gives a
polynomial radical bound `c ≤ C · rad(abc)^(n+1)`.  The two radical-power shadows
below are just `n = 1` and `n = 2`. -/
theorem abc_pow_bound (abc : AbcConjecture) (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ C * (rad (a * b * c) : ℝ) ^ (n + 1) := by
  obtain ⟨C, hC⟩ := abc (n : ℝ) (by exact_mod_cast lt_of_lt_of_le zero_lt_one hn)
  refine ⟨C, ?_⟩
  intro a b c ha hb hsum hcop
  have h := hC a b c ha hb hsum hcop
  rw [show (1 : ℝ) + (n : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast] at h
  exact h

/-- **C1 — quadratic radical bound.**  abc ⟹ `c ≤ C · rad(abc)²`.  The clean,
ε-free form of abc. -/
theorem abc_radical_sq (abc : AbcConjecture) :
    ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ C * (rad (a * b * c) : ℝ) ^ 2 := by
  simpa using abc_pow_bound abc 1 le_rfl

/-- **C2 — cubic radical bound.**  abc ⟹ `c ≤ C · rad(abc)³`.  Same move as C1 at
ε = 2; both factor through `abc_pow_bound`. -/
theorem abc_radical_cube (abc : AbcConjecture) :
    ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ C * (rad (a * b * c) : ℝ) ^ 3 := by
  simpa using abc_pow_bound abc 2 (by norm_num)

/-- **C3 — triple-product bound.**  abc ⟹ `a·b·c ≤ C · rad(abc)⁶`.  Since
`a, b ≤ c` we have `a·b·c ≤ c³`, and cubing the quadratic bound C1 gives the
radical sixth power. -/
theorem abc_triple_product (abc : AbcConjecture) :
    ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      ((a * b * c : ℕ) : ℝ) ≤ C * (rad (a * b * c) : ℝ) ^ 6 := by
  obtain ⟨C, hC⟩ := abc_radical_sq abc
  refine ⟨C ^ 3, ?_⟩
  intro a b c ha hb hsum hcop
  have hc := hC a b c ha hb hsum hcop
  have habc_le_c3 : ((a * b * c : ℕ) : ℝ) ≤ (c : ℝ) ^ 3 := by
    have hac : a ≤ c := by omega
    have hbc : b ≤ c := by omega
    have hnat : a * b * c ≤ c ^ 3 := by
      calc a * b * c ≤ c * c * c := Nat.mul_le_mul (Nat.mul_le_mul hac hbc) le_rfl
        _ = c ^ 3 := by ring
    exact_mod_cast hnat
  have hcube : (c : ℝ) ^ 3 ≤ (C * (rad (a * b * c) : ℝ) ^ 2) ^ 3 := by
    gcongr
  calc ((a * b * c : ℕ) : ℝ)
      ≤ (c : ℝ) ^ 3 := habc_le_c3
    _ ≤ (C * (rad (a * b * c) : ℝ) ^ 2) ^ 3 := hcube
    _ = C ^ 3 * (rad (a * b * c) : ℝ) ^ 6 := by ring

end ShtukaHeight.Shadows
