/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import ShtukaHeight.Reductions.ProductFormulaObject
import ShtukaHeight.Conjecture.Radical

/-!
# The genuine integer product formula as `AdelicData` (idea 5)

Until now `AdelicData` was abstract: any finite family of reals summing to `0`.
Here it is instantiated by the real arithmetic of a positive integer `n`.

Places: the archimedean place `none` and one place `some p` for each prime
`p ∣ n` (index type `Option n.primeFactors`).  Local log-norms:

  `val none     =  log n`                   (archimedean)
  `val (some p) = −v_p(n) · log p`           (non-archimedean)

The product formula `∑ val = 0` is now a THEOREM: it is the logarithm of unique
factorization `n = ∏ p^(v_p(n))` (`log_eq_sum_factorization`).  So `pos = log n`
and `neg = Σ v_p(n) log p = log n`.

Consequence (`abc_iff_integerAdelic`): with the genuine object, the archimedean
input of the Vojta chain holds with equality, and abc is equivalent to the
non-archimedean bound `neg ≤ (1+ε)·log rad(abc) + C` for `n = c`.  The open
content is exactly that bound — nothing in the scaffold is assumed any more.

All theorems are gap-free (standard three axioms).
-/

namespace ShtukaHeight.Reductions

open ShtukaHeight.Conjecture Finset

/-- **Unique factorization, logged.**  `log n = Σ_{p | n} v_p(n) · log p`. -/
theorem log_eq_sum_factorization {n : ℕ} (hn : n ≠ 0) :
    Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
  have hprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization]
  conv_lhs => rw [hprod]
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity

/-- **The integer product formula as one global section.** -/
noncomputable def integerAdelic (n : ℕ) (hn : n ≠ 0) : AdelicData (Option n.primeFactors) where
  val := fun v => match v with
    | none => Real.log n
    | some p => -((n.factorization p : ℝ) * Real.log p)
  arch := {none}
  pf := by
    rw [Fintype.sum_option]
    simp only
    rw [Finset.sum_neg_distrib,
      Finset.sum_coe_sort n.primeFactors (fun p => (n.factorization p : ℝ) * Real.log p),
      ← log_eq_sum_factorization hn]
    ring

/-- The archimedean side is `log n`. -/
theorem integerAdelic_pos {n : ℕ} (hn : n ≠ 0) : (integerAdelic n hn).pos = Real.log n := by
  simp [AdelicData.pos, integerAdelic]

/-- The non-archimedean side is `log n` too — now forced, not assumed. -/
theorem integerAdelic_neg {n : ℕ} (hn : n ≠ 0) : (integerAdelic n hn).neg = Real.log n := by
  rw [← (integerAdelic n hn).pos_eq_neg, integerAdelic_pos]

/-- Non-vacuity: for `n = 12 = 2²·3` both sides equal `log 12 ≠ 0`. -/
theorem integerAdelic_nonvacuous :
    (integerAdelic 12 (by norm_num)).pos = (integerAdelic 12 (by norm_num)).neg ∧
      (integerAdelic 12 (by norm_num)).pos ≠ 0 := by
  refine ⟨AdelicData.pos_eq_neg _, ?_⟩
  rw [integerAdelic_pos]
  exact (Real.log_pos (by norm_num)).ne'

/-- **Idea 5 (proved).**  With the genuine integer section at `c`, abc is exactly
the non-archimedean bound `neg ≤ (1+ε)·log rad(abc) + C`. -/
theorem abc_iff_integerAdelic :
    AbcConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℕ, ∀ hc : c ≠ 0,
        0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (integerAdelic c hc).neg ≤ (1 + ε) * Real.log (rad (a * b * c)) + C := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC⟩ := h ε hε
    -- the constant is positive (test on `1 + 1 = 2`)
    have hCpos : 0 < C := by
      have h2 := hC 1 1 2 one_pos one_pos rfl (Nat.coprime_one_left 1)
      have hR : (0 : ℝ) < (rad (1 * 1 * 2) : ℝ) ^ (1 + ε) :=
        Real.rpow_pos_of_pos (by exact_mod_cast rad_pos _) _
      by_contra hneg
      have : C * (rad (1 * 1 * 2) : ℝ) ^ (1 + ε) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hneg) hR.le
      norm_num at h2; linarith
    refine ⟨Real.log C, fun a b c hc ha hb hsum hab => ?_⟩
    rw [integerAdelic_neg]
    have hR : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos _
    have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc
    have hle := Real.log_le_log hc0 (hC a b c ha hb hsum hab)
    rw [Real.log_mul hCpos.ne' (Real.rpow_pos_of_pos hR _).ne', Real.log_rpow hR] at hle
    linarith
  · intro h ε hε
    obtain ⟨C, hC⟩ := h ε hε
    refine ⟨Real.exp C, fun a b c ha hb hsum hab => ?_⟩
    have hc : c ≠ 0 := by omega
    have hb' := hC a b c hc ha hb hsum hab
    rw [integerAdelic_neg] at hb'
    have hR : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos _
    have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc
    have hrhs : 0 < Real.exp C * (rad (a * b * c) : ℝ) ^ (1 + ε) :=
      mul_pos (Real.exp_pos C) (Real.rpow_pos_of_pos hR _)
    rw [← Real.log_le_log_iff hc0 hrhs, Real.log_mul (Real.exp_pos C).ne'
      (Real.rpow_pos_of_pos hR _).ne', Real.log_exp, Real.log_rpow hR]
    linarith

end ShtukaHeight.Reductions
