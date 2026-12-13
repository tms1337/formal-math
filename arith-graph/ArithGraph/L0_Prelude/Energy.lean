import ArithGraph.L0_Prelude.Walk

/-!
# Energy conservation for walks

`walkLen` is additive under multiplication, conserved by `gcd`/`lcm`, splits into support plus
excess, and is not conserved by addition.
-/

namespace ArithGraph

theorem walkLen_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    walkLen (a * b) = walkLen a + walkLen b := by
  rw [walkLen_eq_log (Nat.mul_ne_zero ha hb), walkLen_eq_log ha, walkLen_eq_log hb,
    Nat.cast_mul, Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb)]

theorem walkLen_gcd_add_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    walkLen (Nat.gcd a b) + walkLen (Nat.lcm a b) = walkLen a + walkLen b := by
  have hg : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
  have hl : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  rw [← walkLen_mul hg hl, Nat.gcd_mul_lcm, walkLen_mul ha hb]

theorem rad_dvd (n : ℕ) : rad n ∣ n := Nat.prod_primeFactors_dvd n

theorem walkLen_eq_support_add_excess {n : ℕ} (hn : n ≠ 0) :
    walkLen n = support n + walkLen (n / rad n) := by
  have hr : rad n ≠ 0 := (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_rad n)).ne'
  have hq : n / rad n ≠ 0 := by
    intro h
    rw [Nat.div_eq_zero_iff_lt (Nat.pos_of_ne_zero hr)] at h
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (rad_dvd n)) (not_le.mpr h)
  conv_lhs => rw [← Nat.div_mul_cancel (rad_dvd n)]
  rw [walkLen_mul hq hr, support_eq_log_rad, walkLen_eq_log hr, add_comm]

theorem walkLen_add_ne : walkLen (1 + 1) ≠ walkLen 1 + walkLen 1 := by
  rw [walkLen_eq_log (by norm_num), walkLen_eq_log one_ne_zero]
  norm_num

end ArithGraph
