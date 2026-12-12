/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import ShtukaHeight.Shadows.QualityBank
import Mathlib.Tactic.IntervalCases

/-!
# The cube-free ladder: unconditional abc on the `k`-free families

The abc conjecture is open.  This file proves, **unconditionally**, a ladder of
bounds indexed by an exponent cap `k`.

Write `E_k(n) = ∏_{p | n} p^(v_p(n) − k)` (truncated subtraction) for the
`k`-excess of `n`: the part of `n` lying above exponent `k` at every prime.  Then

  `n ≤ rad(n)^k · E_k(n)`                         (`self_le_rad_pow_mul_powerExcess`)

prime by prime (`p^e ≤ p^k · p^(e−k)`).  For a triple `a + b = c` with `a, b > 0`
one has `ab ≥ c − 1` (as `(a−1)(b−1) ≥ 0`), hence `abc ≥ c(c−1)`, so

  `c · (c − 1) ≤ rad(abc)^k · E_k(abc)`           (`abc_ladder`)

**Rung `k`.**  If `abc` is `(k+1)`-free (every exponent `≤ k`), then `E_k(abc) = 1`
and `(c − 1)^2 ≤ c(c−1) ≤ rad(abc)^k` (`abc_powFree_rung`): the exponent of `rad`
needed is `k/2`.

**Rung `2` (cube-free).**  With `cubeExcess = E_2`, the main theorem is
`c(c−1) ≤ rad(abc)^2 · cubeExcess(abc)` (`abc_cubeExcess`), and if `abc` is
cube-free then `c ≤ rad(abc)` (`abc_cubeFree`) — the sharp abc bound (`C = 1`,
`ε = 0`).  This strictly extends `abc_squarefree` (which needs `c` squarefree):
`4 + 5 = 9` has `c = 9` and `a = 4` both non-squarefree, `abc = 180 = 2²·3²·5`
cube-free, and `9 ≤ 30 = rad 180` (`abc_cubeFree_sat_4_5_9`).

On `1 + 8 = 9` (`abc = 72 = 2³·3²`, not cube-free) the main theorem is an
**equality**: `9 · 8 = 72 = 6² · 2` (`abc_cubeExcess_sharp_1_8_9`).

No coprimality is needed anywhere.  Nothing here says anything about abc for
triples whose `abc` has large cube-full part; that is where abc lives.
All theorems are gap-free (standard three axioms).
-/

namespace ShtukaHeight.Shadows

open ShtukaHeight.Conjecture

/-! ## Excess above exponent `k` -/

/-- The `k`-excess `E_k(n) = ∏_{p | n} p^(v_p(n) − k)` (truncated subtraction). -/
def powerExcess (k n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p - k)

/-- The cube-full excess `∏_{p | n} p^(v_p(n) − 2)` (truncated subtraction). -/
def cubeExcess (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 2)

/-- `cubeExcess` is the rung-`2` excess. -/
theorem cubeExcess_eq_powerExcess_two (n : ℕ) : cubeExcess n = powerExcess 2 n := rfl

/-- `n` is `k`-free: no prime `k`-th power divides `n`.  (`PowFree 2` is
squarefreeness for `n ≠ 0`; `PowFree 3` is cube-freeness.) -/
def PowFree (k n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n

/-- `n` is cube-free: no prime cube divides `n` (every exponent is `≤ 2`). -/
def CubeFree (n : ℕ) : Prop :=
  PowFree 3 n

/-- **Prime-by-prime split.**  `n ≤ rad(n)^k · E_k(n)` for `n ≠ 0`. -/
theorem self_le_rad_pow_mul_powerExcess (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    n ≤ rad n ^ k * powerExcess k n := by
  have hprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization]
  calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hprod
    _ ≤ ∏ p ∈ n.primeFactors, (p ^ k * p ^ (n.factorization p - k)) := by
        refine Finset.prod_le_prod' fun p hp => ?_
        have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
        rw [← pow_add]
        exact Nat.pow_le_pow_right hp1 (by omega)
    _ = rad n ^ k * powerExcess k n := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow, rad, powerExcess]; rfl

/-- **Rung 2 of the split.**  `n ≤ rad(n)^2 · cubeExcess(n)` for `n ≠ 0`. -/
theorem self_le_rad_sq_mul_cubeExcess {n : ℕ} (hn : n ≠ 0) :
    n ≤ rad n ^ 2 * cubeExcess n :=
  self_le_rad_pow_mul_powerExcess 2 hn

/-- For `n ≠ 0`: `n` is `(k+1)`-free iff its `k`-excess is `1`. -/
theorem powFree_succ_iff_powerExcess_eq_one (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    PowFree (k + 1) n ↔ powerExcess k n = 1 := by
  constructor
  · intro h
    refine Finset.prod_eq_one fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hle : n.factorization p ≤ k := by
      by_contra hlt
      exact h p hpp ((hpp.pow_dvd_iff_le_factorization hn).mpr (by omega))
    rw [Nat.sub_eq_zero_of_le hle, pow_zero]
  · intro h p hp hdvd
    have hmem : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_pow_self p (by omega)) hdvd, hn⟩
    have hle : k + 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp hdvd
    have hfac : p ^ (n.factorization p - k) ∣ powerExcess k n :=
      Finset.dvd_prod_of_mem (fun q => q ^ (n.factorization q - k)) hmem
    rw [h, Nat.dvd_one, Nat.pow_eq_one] at hfac
    rcases hfac with h1 | h0
    · exact hp.one_lt.ne' h1
    · omega

/-- For `n ≠ 0`: `n` is cube-free iff `cubeExcess n = 1`. -/
theorem cubeFree_iff_cubeExcess_eq_one {n : ℕ} (hn : n ≠ 0) :
    CubeFree n ↔ cubeExcess n = 1 :=
  powFree_succ_iff_powerExcess_eq_one 2 hn

/-! ## The ladder for abc-triples -/

/-- For `a, b > 0` with `a + b = c`: `c · (c − 1) ≤ a · b · c` (as `ab ≥ c − 1`). -/
theorem mul_pred_le_abc {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c) :
    c * (c - 1) ≤ a * b * c := by
  have hab : c - 1 ≤ a * b := by
    subst hsum
    have : (a - 1) * (b - 1) + (a + b - 1) = a * b := by
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring_nf; omega
    omega
  calc c * (c - 1) = (c - 1) * c := Nat.mul_comm _ _
    _ ≤ a * b * c := Nat.mul_le_mul_right c hab

/-- **The ladder (every rung `k`).**  For `a, b > 0`, `a + b = c`:
`c · (c − 1) ≤ rad(abc)^k · E_k(abc)`. -/
theorem abc_ladder (k : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c) :
    c * (c - 1) ≤ rad (a * b * c) ^ k * powerExcess k (a * b * c) := by
  have habc : a * b * c ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' hb.ne') (by omega)
  exact (mul_pred_le_abc ha hb hsum).trans (self_le_rad_pow_mul_powerExcess k habc)

/-- **Main theorem (rung 2).**  For `a, b > 0`, `a + b = c`:
`c · (c − 1) ≤ rad(abc)^2 · cubeExcess(abc)`. -/
theorem abc_cubeExcess {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c) :
    c * (c - 1) ≤ rad (a * b * c) ^ 2 * cubeExcess (a * b * c) :=
  abc_ladder 2 ha hb hsum

/-- **Rung `k`, `(k+1)`-free case.**  If `abc` is `(k+1)`-free then
`(c − 1)^2 ≤ c · (c − 1) ≤ rad(abc)^k`. -/
theorem abc_powFree_rung (k : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (hfree : PowFree (k + 1) (a * b * c)) :
    (c - 1) ^ 2 ≤ c * (c - 1) ∧ c * (c - 1) ≤ rad (a * b * c) ^ k := by
  have habc : a * b * c ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' hb.ne') (by omega)
  have hE := (powFree_succ_iff_powerExcess_eq_one k habc).mp hfree
  refine ⟨?_, ?_⟩
  · rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le c 1)
  · simpa [hE] using abc_ladder k ha hb hsum

/-- **Unconditional abc on the cube-free family.**  If `abc` is cube-free then
`c ≤ rad(abc)` — the sharp abc bound (`C = 1`, `ε = 0`). -/
theorem abc_cubeFree {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (hcf : CubeFree (a * b * c)) : c ≤ rad (a * b * c) := by
  have h := (abc_powFree_rung 2 ha hb hsum hcf).2
  by_contra hlt
  have hlt' : rad (a * b * c) < c := Nat.lt_of_not_le hlt
  have hr := rad_pos (a * b * c)
  have h1 : rad (a * b * c) ≤ c - 1 := by omega
  have hc1 : 0 < c - 1 := by omega
  have h2 : rad (a * b * c) ^ 2 < c * (c - 1) := by
    rw [sq]
    exact Nat.mul_lt_mul_of_lt_of_le hlt' h1 hc1
  omega

/-! ## Non-vacuity -/

/-- `12 = 2²·3` is cube-free. -/
theorem cubeFree_twelve : CubeFree 12 := by
  intro p hp h
  have hle : p ^ 3 ≤ 12 := Nat.le_of_dvd (by norm_num) h
  have hp2 : p ≤ 2 := by
    by_contra hgt
    have : 3 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  interval_cases p <;>
    first | (revert h; decide) | (revert hp; norm_num)

/-- `180 = 2²·3²·5` is cube-free. -/
theorem cubeFree_oneEighty : CubeFree 180 := by
  intro p hp h
  have hle : p ^ 3 ≤ 180 := Nat.le_of_dvd (by norm_num) h
  have hp5 : p ≤ 5 := by
    by_contra hgt
    have : 6 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  interval_cases p <;>
    first | (revert h; decide) | (revert hp; norm_num)

/-- Witness `1 + 3 = 4`: `abc = 12` is cube-free, `c = 4` is NOT squarefree,
and `4 ≤ rad 12 = 6`. -/
theorem abc_cubeFree_sat_1_3_4 :
    0 < 1 ∧ 0 < 3 ∧ 1 + 3 = 4 ∧ Nat.Coprime 1 3 ∧ CubeFree (1 * 3 * 4) ∧
      ¬ Squarefree 4 ∧ rad (1 * 3 * 4) = 6 ∧ 4 ≤ rad (1 * 3 * 4) := by
  have hR : rad (1 * 3 * 4) = 6 := by
    rw [rad_abc_split (by norm_num : 1 + 3 = 4) (Nat.coprime_one_left 3),
      show (4 : ℕ) = 2 ^ 2 by norm_num, rad_prime_pow Nat.prime_two (by norm_num),
      rad_prime Nat.prime_three]
    simp [rad]
  have hcf : CubeFree (1 * 3 * 4) := cubeFree_twelve
  refine ⟨by norm_num, by norm_num, rfl, Nat.coprime_one_left 3, hcf, ?_, hR,
    abc_cubeFree (by norm_num) (by norm_num) rfl hcf⟩
  intro h
  have h2 : IsUnit (2 : ℕ) := h 2 (by norm_num)
  rw [Nat.isUnit_iff] at h2
  norm_num at h2

/-- Witness `4 + 5 = 9`: `abc = 180` is cube-free, while `c = 9` and `a = 4` are
both NOT squarefree (so neither `abc_squarefree` nor `abc_twoSquarefree` applies),
and `9 ≤ rad 180 = 30`. -/
theorem abc_cubeFree_sat_4_5_9 :
    0 < 4 ∧ 0 < 5 ∧ 4 + 5 = 9 ∧ Nat.Coprime 4 5 ∧ CubeFree (4 * 5 * 9) ∧
      ¬ Squarefree 9 ∧ ¬ Squarefree 4 ∧ rad (4 * 5 * 9) = 30 ∧ 9 ≤ rad (4 * 5 * 9) := by
  have hR : rad (4 * 5 * 9) = 30 := by
    rw [rad_abc_split (by norm_num : 4 + 5 = 9) (by norm_num),
      show (4 : ℕ) = 2 ^ 2 by norm_num, rad_prime_pow Nat.prime_two (by norm_num),
      rad_prime Nat.prime_five, show (9 : ℕ) = 3 ^ 2 by norm_num,
      rad_prime_pow Nat.prime_three (by norm_num)]
  have hcf : CubeFree (4 * 5 * 9) := cubeFree_oneEighty
  refine ⟨by norm_num, by norm_num, rfl, by norm_num, hcf, ?_, ?_, hR,
    abc_cubeFree (by norm_num) (by norm_num) rfl hcf⟩
  · intro h
    have h3 : IsUnit (3 : ℕ) := h 3 (by norm_num)
    rw [Nat.isUnit_iff] at h3
    norm_num at h3
  · intro h
    have h2 : IsUnit (2 : ℕ) := h 2 (by norm_num)
    rw [Nat.isUnit_iff] at h2
    norm_num at h2

/-- `cubeExcess 72 = 2` (`72 = 2³ · 3²`). -/
theorem cubeExcess_seventyTwo : cubeExcess 72 = 2 := by
  have h72 : (72 : ℕ) = 2 ^ 3 * 3 ^ 2 := by norm_num
  have hpf : (72 : ℕ).primeFactors = {2, 3} := by
    rw [h72, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
    rfl
  have hf : (72 : ℕ).factorization = Finsupp.single 2 3 + Finsupp.single 3 2 := by
    rw [h72, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  rw [cubeExcess, hpf, hf]
  simp [Finsupp.single_apply]

/-- **Main theorem on a non-cube-free triple, sharp.**  `1 + 8 = 9`: `abc = 72 = 2³·3²`
is NOT cube-free, and `c(c−1) = 72 = rad(72)^2 · cubeExcess(72) = 36 · 2`, so the
main theorem `abc_cubeExcess` holds with equality. -/
theorem abc_cubeExcess_sharp_1_8_9 :
    ¬ CubeFree (1 * 8 * 9) ∧ rad (1 * 8 * 9) = 6 ∧ cubeExcess (1 * 8 * 9) = 2 ∧
      9 * (9 - 1) ≤ rad (1 * 8 * 9) ^ 2 * cubeExcess (1 * 8 * 9) ∧
      9 * (9 - 1) = rad (1 * 8 * 9) ^ 2 * cubeExcess (1 * 8 * 9) := by
  have hR : rad (1 * 8 * 9) = 6 := powerfulSplit_sat.2.2.2
  have hE : cubeExcess (1 * 8 * 9) = 2 := cubeExcess_seventyTwo
  refine ⟨?_, hR, hE, abc_cubeExcess (by norm_num) (by norm_num) rfl, ?_⟩
  · intro h
    exact h 2 Nat.prime_two (by norm_num)
  · rw [hR, hE]
    norm_num

end ShtukaHeight.Shadows
