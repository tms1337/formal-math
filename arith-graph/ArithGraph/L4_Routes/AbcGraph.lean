import ArithGraph.L0_Prelude.Walk

/-!
# abc in the graph

For coprime `a + b = c`, the walk of `c` is at most `(1 + ε)` times the support of the walk of
`abc`, plus a constant. Taking logarithms, this is exactly the classical abc conjecture.
The archive's form, with the explicit constant `tower 3 (12 n + 90)` at `ε = 1/(n+1)`,
implies the graph form. At `ε = 0, C = 0` the graph form fails: `1 + 8 = 9`.
-/

namespace ArithGraph

/-- abc in the graph: walk length of `c` against the support of `abc`. -/
def AbcGraph : Prop := ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    walkLen c ≤ (1 + ε) * support (a * b * c) + C

/-- The classical abc conjecture. -/
def AbcClassical : Prop := ∀ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b →
    a + b = c → (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε)

/-- Iterated powers of two: `tower 0 x = x`, `tower (h + 1) x = 2 ^ tower h x`. -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

/-- abc with the explicit constant `tower 3 (12 n + 90)` at `ε = 1 / (n + 1)`. -/
def AbcTowerForm : Prop := ∀ n : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ (tower 3 (12 * n + 90) : ℝ) * (rad (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))

/-- The log form of one abc inequality. -/
theorem le_mul_rpow_iff_log {c R K e : ℝ} (hc : 0 < c) (hR : 0 < R) (hK : 0 < K) :
    c ≤ K * R ^ e ↔ Real.log c ≤ e * Real.log R + Real.log K := by
  rw [← Real.log_le_log_iff hc (by positivity), Real.log_mul hK.ne' (by positivity),
    Real.log_rpow hR]
  constructor <;> intro h <;> linarith

theorem abcGraph_iff_classical : AbcGraph ↔ AbcClassical := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC⟩ := h ε hε
    refine ⟨Real.exp C, Real.exp_pos C, fun a b c ha hb hab habc => ?_⟩
    have hc : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
    have hR : (0 : ℝ) < rad (a * b * c) := by exact_mod_cast one_le_rad _
    rw [le_mul_rpow_iff_log hc hR (Real.exp_pos C), Real.log_exp]
    have := hC a b c ha hb hab habc
    rwa [walkLen_eq_log (by omega), support_eq_log_rad] at this
  · intro h ε hε
    obtain ⟨K, hK, hKc⟩ := h ε hε
    refine ⟨Real.log K, fun a b c ha hb hab habc => ?_⟩
    have hc : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
    have hR : (0 : ℝ) < rad (a * b * c) := by exact_mod_cast one_le_rad _
    rw [walkLen_eq_log (by omega), support_eq_log_rad]
    exact (le_mul_rpow_iff_log hc hR hK).mp (hKc a b c ha hb hab habc)

theorem tower_pos (h x : ℕ) (hh : 0 < h) : 0 < tower h x := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_lt hh
  simp only [zero_add, tower]
  positivity

theorem abcGraph_of_towerForm : AbcTowerForm → AbcGraph := by
  intro h
  refine abcGraph_iff_classical.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hT : (0 : ℝ) < (tower 3 (12 * n + 90) : ℝ) :=
    Nat.cast_pos.mpr (tower_pos 3 (12 * n + 90) (by norm_num))
  have key : ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (c : ℝ) ≤ (tower 3 (12 * n + 90) : ℝ) * (rad (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) :=
    h n
  generalize (tower 3 (12 * n + 90) : ℝ) = T at hT key
  refine ⟨T, hT, fun a b c ha hb hab habc => (key a b c ha hb hab habc).trans ?_⟩
  have hR : (1 : ℝ) ≤ rad (a * b * c) := by exact_mod_cast one_le_rad _
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) hT.le

theorem rad_one_mul_eight_mul_nine : rad (1 * 8 * 9) = 6 := by
  rw [rad, show (1 * 8 * 9 : ℕ) = 2 ^ 3 * 3 ^ 2 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
  decide

theorem abc_epsilon_zero_false : ¬ ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    walkLen c ≤ (1 + 0) * support (a * b * c) + 0 := by
  intro h
  have := h 1 8 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [walkLen_eq_log (by norm_num), support_eq_log_rad, rad_one_mul_eight_mul_nine] at this
  have hlt : Real.log ((6 : ℕ) : ℝ) < Real.log ((9 : ℕ) : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end ArithGraph
