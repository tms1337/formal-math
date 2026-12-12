/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import ShtukaHeight.Conjecture.Radical
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Frey–Szpiro sandwich:  abc ⟹ Frey–Szpiro ⟹ abc with exponent 3/2

The Frey curve of a triple `a + b = c` is `E : y² = x (x − a) (x + b)`, as a
genuine Mathlib `WeierstrassCurve ℤ` (`freyCurve`).  Its discriminant is
`Δ = 16 · a² · b² · c²` (`freyCurve_Δ`, computed from Mathlib's definition).

Szpiro's conjecture bounds `|Δ|` by the conductor to the power `6 + ε`.  The
conductor of the Frey curve agrees with `rad(abc)` up to a bounded power of `2`
(a standard fact, NOT formalized here), so we state the Frey-curve form with
`rad(abc)` in place of the conductor:

  `FreySzpiro : 16 (abc)² ≤ C · rad(abc)^(6+ε)`          (`def : Prop`, OPEN)

Proved:
* `abc_implies_freySzpiro` — abc ⟹ FreySzpiro (since `abc ≤ c³`).
* `freySzpiro_implies_weakAbc` — FreySzpiro ⟹ abc with exponent `3/2`
  (since `c⁴ ≤ 4 (abc)²`, because `c ≤ 2ab`).

So the Szpiro-type bound sits strictly between abc and the weaker "abc(3/2)",
and the elliptic-curve object is a real Mathlib curve, not a stand-in.
All theorems are gap-free (standard three axioms).
-/

namespace ShtukaHeight.Shadows

open ShtukaHeight.Conjecture

/-- The Frey curve `y² = x (x − a) (x + b) = x³ + (b − a) x² − ab x`. -/
def freyCurve (a b : ℤ) : WeierstrassCurve ℤ :=
  { a₁ := 0, a₂ := b - a, a₃ := 0, a₄ := -(a * b), a₆ := 0 }

/-- **Frey discriminant.**  `Δ(E) = 16 · a² · b² · (a + b)²`. -/
theorem freyCurve_Δ (a b : ℤ) : (freyCurve a b).Δ = 16 * a ^ 2 * b ^ 2 * (a + b) ^ 2 := by
  simp [freyCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Witness: for `1 + 8 = 9` the Frey discriminant is `16 · 72² = 82944`. -/
theorem freyCurve_Δ_witness : (freyCurve 1 8).Δ = 82944 := by
  rw [freyCurve_Δ]; norm_num

/-- **abc with exponent `θ`** (`θ = 1` is abc itself).  `def : Prop`, OPEN: no exponent `θ` is proved in this library
(the best known unconditional bounds are exponential, Stewart–Yu). -/
def WeakAbc (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ C * (rad (a * b * c) : ℝ) ^ (θ + ε)

/-- abc is exactly `WeakAbc 1`. -/
theorem abc_iff_weakAbc_one : AbcConjecture ↔ WeakAbc 1 := Iff.rfl

/-- **Statement (OPEN, asserts nothing).**  Szpiro's inequality for Frey curves,
with `rad(abc)` in place of the conductor. -/
def FreySzpiro : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      ((16 * (a * b * c) ^ 2 : ℕ) : ℝ) ≤ C * (rad (a * b * c) : ℝ) ^ (6 + ε)

/-- In a positive triple `a + b = c`, `c ≤ 2ab`. -/
theorem c_le_two_mul {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c) :
    c ≤ 2 * a * b := by
  subst hsum; nlinarith

/-- **abc ⟹ FreySzpiro.** -/
theorem abc_implies_freySzpiro : AbcConjecture → FreySzpiro := by
  intro habc ε hε
  obtain ⟨C, hC⟩ := habc (ε / 6) (by positivity)
  refine ⟨16 * C ^ 6, fun a b c ha hb hsum hab => ?_⟩
  have hR : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos _
  have hc : (c : ℝ) ≤ C * (rad (a * b * c) : ℝ) ^ (1 + ε / 6) := hC a b c ha hb hsum hab
  -- `abc ≤ c³`
  have habc3 : a * b * c ≤ c ^ 3 := by
    have h1 : a ≤ c := by omega
    have h2 : b ≤ c := by omega
    calc a * b * c ≤ c * c * c := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl
      _ = c ^ 3 := by ring
  have hsq : ((a * b * c) ^ 2 : ℕ) ≤ c ^ 6 := by
    calc (a * b * c) ^ 2 ≤ (c ^ 3) ^ 2 := Nat.pow_le_pow_left habc3 2
      _ = c ^ 6 := by ring
  have hc6 : ((c : ℝ)) ^ 6 ≤ (C * (rad (a * b * c) : ℝ) ^ (1 + ε / 6)) ^ 6 :=
    pow_le_pow_left₀ (by positivity) hc 6
  have hpow : ((rad (a * b * c) : ℝ) ^ (1 + ε / 6)) ^ 6 = (rad (a * b * c) : ℝ) ^ (6 + ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]; congr 1; push_cast; ring
  calc ((16 * (a * b * c) ^ 2 : ℕ) : ℝ) = 16 * (((a * b * c) ^ 2 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ 16 * ((c : ℝ)) ^ 6 := by
        have : (((a * b * c) ^ 2 : ℕ) : ℝ) ≤ ((c ^ 6 : ℕ) : ℝ) := by exact_mod_cast hsq
        push_cast at this ⊢; linarith
    _ ≤ 16 * (C * (rad (a * b * c) : ℝ) ^ (1 + ε / 6)) ^ 6 := by linarith
    _ = 16 * C ^ 6 * (rad (a * b * c) : ℝ) ^ (6 + ε) := by rw [mul_pow, hpow]; ring

/-- **FreySzpiro ⟹ abc with exponent `3/2`.** -/
theorem freySzpiro_implies_weakAbc : FreySzpiro → WeakAbc (3 / 2) := by
  intro hS ε hε
  obtain ⟨C, hC⟩ := hS (4 * ε) (by positivity)
  refine ⟨(C / 4) ^ ((1 : ℝ) / 4), fun a b c ha hb hsum hab => ?_⟩
  have hR : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos _
  have hS' := hC a b c ha hb hsum hab
  -- `c⁴ ≤ 4 (abc)²`
  have h4 : c ^ 4 ≤ 4 * (a * b * c) ^ 2 := by
    have h2 := c_le_two_mul ha hb hsum
    calc c ^ 4 = c ^ 2 * c ^ 2 := by ring
      _ ≤ (2 * a * b) ^ 2 * c ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left h2 2) le_rfl
      _ = 4 * (a * b * c) ^ 2 := by ring
  have hc4 : ((c : ℝ)) ^ 4 ≤ C / 4 * (rad (a * b * c) : ℝ) ^ (6 + 4 * ε) := by
    have : (((c ^ 4 : ℕ)) : ℝ) ≤ ((4 * (a * b * c) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h4
    have e : ((16 * (a * b * c) ^ 2 : ℕ) : ℝ) = 4 * ((4 * (a * b * c) ^ 2 : ℕ) : ℝ) := by
      push_cast; ring
    push_cast at this
    rw [e] at hS'
    push_cast at hS' ⊢
    linarith
  have hC4 : 0 ≤ C / 4 := by
    have hpos : (0 : ℝ) < ((c : ℝ)) ^ 4 := by
      have : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
      positivity
    have hRp : (0 : ℝ) < (rad (a * b * c) : ℝ) ^ (6 + 4 * ε) := Real.rpow_pos_of_pos hR _
    by_contra hneg
    have : C / 4 * (rad (a * b * c) : ℝ) ^ (6 + 4 * ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hneg) hRp.le
    linarith
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := by positivity
  -- take fourth roots
  have hroot := Real.rpow_le_rpow (by positivity) hc4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc0,
    Real.mul_rpow hC4 (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le] at hroot
  have e1 : ((4 : ℕ) : ℝ) * (1 / 4) = 1 := by norm_num
  have e2 : (6 + 4 * ε) * (1 / 4) = 3 / 2 + ε := by ring
  rwa [e1, Real.rpow_one, e2] at hroot

/-- The sandwich in one line: abc ⟹ FreySzpiro ⟹ abc(3/2). -/
theorem abc_implies_weakAbc_three_halves : AbcConjecture → WeakAbc (3 / 2) :=
  fun h => freySzpiro_implies_weakAbc (abc_implies_freySzpiro h)

end ShtukaHeight.Shadows
