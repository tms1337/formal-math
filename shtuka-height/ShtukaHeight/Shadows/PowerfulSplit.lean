/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import ShtukaHeight.Shadows.AbcSquarefree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The corrected powerful-part obstruction, and its prime-by-prime form

Write `P(n) = n / rad n` for the powerful part.  For a coprime triple `a + b = c`
the radical splits, `rad(abc) = rad a · rad b · rad c`, and `c = P(c) · rad c`
exactly.  Hence abc is **equivalent** to

  `P(c) ≤ C · rad a · rad b · rad(abc)^ε`                (`PowerfulSplitBound`)

i.e. a large powerful part of `c` is allowed only if `a` and `b` pay for it with
large radicals.  (The tempting bound `P(c) ≤ K · rad(abc)^ε` without the factor
`rad a · rad b` is FALSE — see `Shadows/AbcBoundary`.)

Taking logarithms prime by prime, `log P(c) = Σ_{p | c} (v_p(c) − 1) · log p`
(`log_powerful_eq_excess`), so abc is also equivalent to a bound on this local
excess (`abc_iff_localExcess`).

Both equivalences are reformulations: they move no open content, they only
isolate it.  `PowerfulSplitBound` and `LocalExcessBound` are `def : Prop` and
assert nothing.  All theorems are gap-free (standard three axioms).
-/

namespace ShtukaHeight.Shadows

open ShtukaHeight.Conjecture

/-! ## Arithmetic of a coprime triple -/

/-- In a coprime triple, `a` is coprime to `c = a + b`. -/
theorem coprime_a_c {a b c : ℕ} (hsum : a + b = c) (hab : Nat.Coprime a b) :
    Nat.Coprime a c := by
  subst hsum; exact Nat.coprime_self_add_right.mpr hab

/-- In a coprime triple, `b` is coprime to `c = a + b`. -/
theorem coprime_b_c {a b c : ℕ} (hsum : a + b = c) (hab : Nat.Coprime a b) :
    Nat.Coprime b c := by
  have : b + a = c := by omega
  exact coprime_a_c this hab.symm

/-- **Radical split.**  For a coprime triple, `rad(abc) = rad a · rad b · rad c`. -/
theorem rad_abc_split {a b c : ℕ} (hsum : a + b = c) (hab : Nat.Coprime a b) :
    rad (a * b * c) = rad a * rad b * rad c := by
  have habc : Nat.Coprime (a * b) c :=
    Nat.coprime_mul_iff_left.mpr ⟨coprime_a_c hsum hab, coprime_b_c hsum hab⟩
  rw [rad_mul_coprime habc, rad_mul_coprime hab]

/-- `c = P(c) · rad c` exactly. -/
theorem powerful_mul_rad (c : ℕ) : c / rad c * rad c = c :=
  Nat.div_mul_cancel (rad_dvd c)

/-! ## Idea 1: the corrected obstruction is equivalent to abc -/

/-- **Statement (OPEN, asserts nothing).**  The corrected powerful-part bound. -/
def PowerfulSplitBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      ((c / rad c : ℕ) : ℝ) ≤ C * (rad a : ℝ) * (rad b : ℝ) * (rad (a * b * c) : ℝ) ^ ε

/-- The single-triple core: with the same constant `C`, the abc inequality and the
powerful-split inequality are equivalent. -/
theorem abc_triple_iff_split {a b c : ℕ} (hsum : a + b = c) (hab : Nat.Coprime a b)
    (C ε : ℝ) :
    (c : ℝ) ≤ C * (rad (a * b * c) : ℝ) ^ (1 + ε) ↔
      ((c / rad c : ℕ) : ℝ) ≤ C * (rad a : ℝ) * (rad b : ℝ) * (rad (a * b * c) : ℝ) ^ ε := by
  have hR : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos _
  have hrc : (0 : ℝ) < (rad c : ℝ) := by exact_mod_cast rad_pos c
  have hc : (c : ℝ) = ((c / rad c : ℕ) : ℝ) * (rad c : ℝ) := by
    exact_mod_cast (powerful_mul_rad c).symm
  have hsplit : (rad (a * b * c) : ℝ) = (rad a : ℝ) * (rad b : ℝ) * (rad c : ℝ) := by
    exact_mod_cast rad_abc_split hsum hab
  have hpow : (rad (a * b * c) : ℝ) ^ (1 + ε) =
      (rad (a * b * c) : ℝ) * (rad (a * b * c) : ℝ) ^ ε := by
    rw [Real.rpow_add hR, Real.rpow_one]
  have key : C * (rad (a * b * c) : ℝ) ^ (1 + ε) =
      (C * (rad a : ℝ) * (rad b : ℝ) * (rad (a * b * c) : ℝ) ^ ε) * (rad c : ℝ) := by
    rw [hpow]; nth_rewrite 1 [hsplit]; ring
  rw [hc, key]
  exact mul_le_mul_iff_of_pos_right hrc

/-- **Idea 1 (proved).**  abc is equivalent to the corrected powerful-part bound. -/
theorem abc_iff_powerfulSplit : AbcConjecture ↔ PowerfulSplitBound := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC⟩ := h ε hε
    exact ⟨C, fun a b c ha hb hsum hab =>
      (abc_triple_iff_split hsum hab C ε).mp (hC a b c ha hb hsum hab)⟩
  · intro h ε hε
    obtain ⟨C, hC⟩ := h ε hε
    exact ⟨C, fun a b c ha hb hsum hab =>
      (abc_triple_iff_split hsum hab C ε).mpr (hC a b c ha hb hsum hab)⟩

/-- Non-vacuity on a non-squarefree triple: `1 + 8 = 9` has `P(9) = 3`,
`rad 1 = 1`, `rad 8 = 2`, `rad 72 = 6`. -/
theorem powerfulSplit_sat :
    9 / rad 9 = 3 ∧ rad 1 = 1 ∧ rad 8 = 2 ∧ rad (1 * 8 * 9) = 6 := by
  have h9 : rad 9 = 3 := by
    rw [rad, show (9 : ℕ) = 3 ^ 2 by norm_num,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]; rfl
  have h8 : rad 8 = 2 := by
    rw [rad, show (8 : ℕ) = 2 ^ 3 by norm_num,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]; rfl
  have h1 : rad 1 = 1 := by simp [rad]
  refine ⟨by rw [h9], h1, h8, ?_⟩
  rw [rad_abc_split (by norm_num : 1 + 8 = 9) (Nat.coprime_one_left 8), h1, h8, h9]

/-! ## Idea 10: the prime-by-prime (local excess) form -/

/-- Local excess of `c`: `Σ_{p | c} (v_p(c) − 1) · log p`. -/
noncomputable def excess (c : ℕ) : ℝ :=
  ∑ p ∈ c.primeFactors, ((c.factorization p - 1 : ℕ) : ℝ) * Real.log p

/-- The powerful part as a product over primes: `P(c) = ∏_{p | c} p^(v_p(c) − 1)`. -/
theorem powerful_eq_prod {c : ℕ} (hc : c ≠ 0) :
    c / rad c = ∏ p ∈ c.primeFactors, p ^ (c.factorization p - 1) := by
  have hprod : c = ∏ p ∈ c.primeFactors, p ^ c.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hc]
    rw [Finsupp.prod, Nat.support_factorization]
  have hsplit : ∏ p ∈ c.primeFactors, p ^ c.factorization p =
      (∏ p ∈ c.primeFactors, p ^ (c.factorization p - 1)) * rad c := by
    rw [rad, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h1 : 1 ≤ c.factorization p :=
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hc
        (Nat.dvd_of_mem_primeFactors hp)
    simp only [id]
    rw [← pow_succ, Nat.sub_add_cancel h1]
  refine Nat.div_eq_of_eq_mul_left (rad_pos c) ?_
  rw [← hsplit, ← hprod]

/-- **Idea 10 (proved).**  `log P(c) = Σ_{p | c} (v_p(c) − 1) · log p`. -/
theorem log_powerful_eq_excess {c : ℕ} (hc : c ≠ 0) :
    Real.log ((c / rad c : ℕ) : ℝ) = excess c := by
  rw [powerful_eq_prod hc, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity

/-- Non-vacuity: `excess 9 = log 3` (since `9 = 3²`). -/
theorem excess_nine : excess 9 = Real.log 3 := by
  rw [← log_powerful_eq_excess (by norm_num), powerfulSplit_sat.1]; norm_num

/-- **Statement (OPEN, asserts nothing).**  The local-excess bound. -/
def LocalExcessBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      excess c ≤ Real.log (rad a) + Real.log (rad b) + ε * Real.log (rad (a * b * c)) + C

/-- Any constant witnessing `PowerfulSplitBound` is positive (test on `1 + 1 = 2`). -/
theorem split_const_pos {ε C : ℝ}
    (hC : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      ((c / rad c : ℕ) : ℝ) ≤ C * (rad a : ℝ) * (rad b : ℝ) * (rad (a * b * c) : ℝ) ^ ε) :
    0 < C := by
  have h := hC 1 1 2 one_pos one_pos rfl (Nat.coprime_one_left 1)
  have hP : (1 : ℝ) ≤ ((2 / rad 2 : ℕ) : ℝ) := by
    have : 1 ≤ 2 / rad 2 :=
      Nat.one_le_div_iff (rad_pos 2) |>.mpr (rad_le_self (by norm_num))
    exact_mod_cast this
  have h1 : rad 1 = 1 := by simp [rad]
  rw [h1] at h
  have hR : (0 : ℝ) < (rad (1 * 1 * 2) : ℝ) ^ ε :=
    Real.rpow_pos_of_pos (by exact_mod_cast rad_pos _) ε
  simp only [Nat.cast_one, mul_one] at h
  by_contra hneg
  have hC0 : C ≤ 0 := le_of_not_gt hneg
  have : C * (rad (1 * 1 * 2) : ℝ) ^ ε ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 hR.le
  linarith

/-- **Idea 1 + 10 (proved).**  abc is equivalent to the local-excess bound. -/
theorem abc_iff_localExcess : AbcConjecture ↔ LocalExcessBound := by
  rw [abc_iff_powerfulSplit]
  constructor
  · intro h ε hε
    obtain ⟨C, hC⟩ := h ε hε
    have hCpos := split_const_pos hC
    refine ⟨Real.log C, fun a b c ha hb hsum hab => ?_⟩
    have hc0 : c ≠ 0 := by omega
    have hP : (0 : ℝ) < ((c / rad c : ℕ) : ℝ) := by
      have : 0 < c / rad c :=
        Nat.div_pos (rad_le_self hc0) (rad_pos c)
      exact_mod_cast this
    have hra : (0 : ℝ) < (rad a : ℝ) := by exact_mod_cast rad_pos a
    have hrb : (0 : ℝ) < (rad b : ℝ) := by exact_mod_cast rad_pos b
    have hR : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos _
    have hle := Real.log_le_log hP (hC a b c ha hb hsum hab)
    rw [log_powerful_eq_excess hc0, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hR] at hle
    linarith
  · intro h ε hε
    obtain ⟨C, hC⟩ := h ε hε
    refine ⟨Real.exp C, fun a b c ha hb hsum hab => ?_⟩
    have hc0 : c ≠ 0 := by omega
    have hP : (0 : ℝ) < ((c / rad c : ℕ) : ℝ) := by
      have : 0 < c / rad c :=
        Nat.div_pos (rad_le_self hc0) (rad_pos c)
      exact_mod_cast this
    have hra : (0 : ℝ) < (rad a : ℝ) := by exact_mod_cast rad_pos a
    have hrb : (0 : ℝ) < (rad b : ℝ) := by exact_mod_cast rad_pos b
    have hR : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos _
    have hrhs : 0 < Real.exp C * (rad a : ℝ) * (rad b : ℝ) * (rad (a * b * c) : ℝ) ^ ε := by
      positivity
    rw [← Real.log_le_log_iff hP hrhs, log_powerful_eq_excess hc0,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow hR]
    linarith [hC a b c ha hb hsum hab]

end ShtukaHeight.Shadows
