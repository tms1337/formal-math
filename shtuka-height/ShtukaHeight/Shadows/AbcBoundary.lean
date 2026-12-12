/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import ShtukaHeight.Shadows.PowerfulSplit

/-!
# Where constant bounds die: the family `1 + (3^(2^k) − 1) = 3^(2^k)`

One explicit family of coprime triples settles three boundary questions:

* `no_constant_abc` (idea 6): abc with `ε = 0` is FALSE — there is no `K` with
  `c ≤ K · rad(abc)` for all triples.  This is the integer analogue of
  Mason–Stothers, and it fails; so the `ε` in abc is necessary.
* `powerful_unbounded` (idea 3): the powerful part `P(c) = c / rad c` is unbounded
  over coprime triples.  A one-line corollary of idea 6 via `abc_boundedPowerful`.
* `naive_powerful_bound_false` (idea 8): the tempting bound
  `P(c) ≤ K · rad(abc)^ε` (WITHOUT the factor `rad a · rad b`) is FALSE already at
  `ε = 1/2`.  So the corrected obstruction `PowerfulSplitBound` really needs that
  factor.

Key arithmetic (`three_pow_two_pow`): `3^(2^(n+1)) = 2^(n+3) · m + 1`, so
`b = c − 1` is divisible by a large power of 2 while `rad b ≤ 2m`.  Then
`rad(abc) ≤ 6m` but `c > 2^(n+3) · m`.

All theorems are gap-free (standard three axioms).
-/

namespace ShtukaHeight.Shadows

open ShtukaHeight.Conjecture

/-- `3^(2^(n+1)) ≡ 1 (mod 2^(n+3))`, with an explicit positive cofactor. -/
theorem three_pow_two_pow (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧ 3 ^ 2 ^ (n + 1) = 2 ^ (n + 3) * m + 1 := by
  induction n with
  | zero => exact ⟨1, one_pos, by norm_num⟩
  | succ n ih =>
    obtain ⟨m, hm, h⟩ := ih
    refine ⟨2 ^ (n + 2) * m ^ 2 + m, by positivity, ?_⟩
    rw [show 2 ^ (n + 1 + 1) = 2 ^ (n + 1) * 2 by ring, pow_mul, h]
    ring

/-- The boundary family, packaged: for each `n` a coprime triple
`1 + b = c` with `rad c = 3`, `rad(abc) ≤ 6m` and `2^(n+3) · m < c`. -/
theorem boundary_family (n : ℕ) :
    ∃ m b c : ℕ, 0 < m ∧ 0 < b ∧ 1 + b = c ∧ Nat.Coprime 1 b ∧ rad c = 3 ∧
      rad (1 * b * c) ≤ 6 * m ∧ 2 ^ (n + 3) * m < c := by
  obtain ⟨m, hm, hc⟩ := three_pow_two_pow n
  refine ⟨m, 2 ^ (n + 3) * m, 3 ^ 2 ^ (n + 1), hm, by positivity, by omega,
    Nat.coprime_one_left _, ?_, ?_, by omega⟩
  · rw [rad, Nat.primeFactors_prime_pow (by positivity) Nat.prime_three]; rfl
  · have hsum : 1 + 2 ^ (n + 3) * m = 3 ^ 2 ^ (n + 1) := by omega
    have hrc : rad (3 ^ 2 ^ (n + 1)) = 3 := by
      rw [rad, Nat.primeFactors_prime_pow (by positivity) Nat.prime_three]; rfl
    have hpf : (2 ^ (n + 3) * m).primeFactors = (2 * m).primeFactors := by
      rw [Nat.primeFactors_mul (by positivity) hm.ne', Nat.primeFactors_mul (by norm_num) hm.ne',
        Nat.primeFactors_prime_pow (by omega) Nat.prime_two, Nat.prime_two.primeFactors]
    have hrb : rad (2 ^ (n + 3) * m) ≤ 2 * m := by
      have : rad (2 ^ (n + 3) * m) = rad (2 * m) := by rw [rad, rad, hpf]
      rw [this]; exact rad_le_self (by omega)
    rw [rad_abc_split hsum (Nat.coprime_one_left _), hrc]
    have h1 : rad 1 = 1 := by simp [rad]
    rw [h1]
    omega

/-- **Idea 6 (proved).**  abc with `ε = 0` is false: no constant `K` gives
`c ≤ K · rad(abc)` for every coprime triple. -/
theorem no_constant_abc :
    ¬ ∃ K : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      c ≤ K * rad (a * b * c) := by
  rintro ⟨K, hK⟩
  obtain ⟨m, b, c, hm, hb, hsum, hcop, -, hR, hc⟩ := boundary_family (6 * K)
  have h := hK 1 b c one_pos hb hsum hcop
  have hpow : 6 * K < 2 ^ (6 * K + 3) :=
    lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1 : K * rad (1 * b * c) ≤ K * (6 * m) := Nat.mul_le_mul_left K hR
  have h2 : K * (6 * m) ≤ 2 ^ (6 * K + 3) * m := by
    rw [← mul_assoc, mul_comm K 6]; exact Nat.mul_le_mul_right m hpow.le
  omega

/-- **Idea 3 (proved).**  The powerful part `c / rad c` is unbounded over coprime
triples.  Corollary of `no_constant_abc` through node ① (`abc_boundedPowerful`). -/
theorem powerful_unbounded :
    ¬ ∃ K : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      c / rad c ≤ K := by
  rintro ⟨K, hK⟩
  exact no_constant_abc ⟨K, fun a b c ha hb hsum hab =>
    abc_boundedPowerful ha hb hsum (hK a b c ha hb hsum hab)⟩

/-- **Idea 8 (proved).**  The naive obstruction `P(c) ≤ K · rad(abc)^ε`, without the
factor `rad a · rad b`, is false at `ε = 1/2`. -/
theorem naive_powerful_bound_false :
    ¬ ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      ((c / rad c : ℕ) : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ ((1 : ℝ) / 2) := by
  rintro ⟨K, hK⟩
  set N : ℕ := ⌈9 * K ^ 2⌉₊
  obtain ⟨m, b, c, hm, hb, hsum, hcop, hrc, hR, hc⟩ := boundary_family N
  have h := hK 1 b c one_pos hb hsum hcop
  -- `c = P(c) · 3`
  have hcP : (c : ℝ) = ((c / rad c : ℕ) : ℝ) * 3 := by
    have := powerful_mul_rad c
    nth_rewrite 2 [hrc] at this
    exact_mod_cast this.symm
  -- `rad(abc) ≤ c`
  have hRc : (rad (1 * b * c) : ℝ) ≤ (c : ℝ) := by
    have : rad (1 * b * c) ≤ c := by
      have : 6 * m ≤ 2 ^ (N + 3) * m :=
        Nat.mul_le_mul_right m (by
          have : 2 ^ 3 ≤ 2 ^ (N + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega)
      omega
    exact_mod_cast this
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hR0 : (0 : ℝ) ≤ (rad (1 * b * c) : ℝ) := by positivity
  set s : ℝ := (c : ℝ) ^ ((1 : ℝ) / 2) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hc0 _
  have hss : s * s = (c : ℝ) := by
    rw [hs, ← Real.rpow_add hc0]; norm_num
  have hmono : (rad (1 * b * c) : ℝ) ^ ((1 : ℝ) / 2) ≤ s :=
    Real.rpow_le_rpow hR0 hRc (by norm_num)
  -- `s · s ≤ 3K · s`, hence `s ≤ 3K` and `c ≤ 9K²`
  have hK0 : 0 ≤ K := by
    by_contra hneg
    have : K * (rad (1 * b * c) : ℝ) ^ ((1 : ℝ) / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hneg)) (by positivity)
    have : (0 : ℝ) < ((c / rad c : ℕ) : ℝ) := by
      have : (0 : ℝ) < (c : ℝ) / 3 := by positivity
      linarith [hcP]
    linarith
  have hle : s * s ≤ 3 * K * s := by
    rw [hss, hcP]
    nlinarith [mul_le_mul_of_nonneg_left hmono hK0]
  have hs3 : s ≤ 3 * K := le_of_mul_le_mul_right (by linarith) hs0
  have hcK : (c : ℝ) ≤ 9 * K ^ 2 := by
    rw [← hss]; nlinarith
  -- but `c > 2^(N+3) > N ≥ 9K²`
  have hNc : (N : ℝ) < (c : ℝ) := by
    have : N < c := by
      have : N < 2 ^ (N + 3) * m :=
        lt_of_lt_of_le (lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by norm_num) (by omega))) (Nat.le_mul_of_pos_right _ hm)
      omega
    exact_mod_cast this
  have hN : 9 * K ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  linarith

end ShtukaHeight.Shadows
