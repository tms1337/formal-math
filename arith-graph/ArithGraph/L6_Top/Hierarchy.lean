import ArithGraph.L0_Prelude.Energy
import ArithGraph.L1_Abstractions.Positivity
import ArithGraph.L1_Abstractions.Bosonic
import ArithGraph.L3_Instances.LeeYangCounter

/-!
# The hierarchy

Unitarity and the 3-4-1 inequality from positivity, the Lee–Yang counterexample (positive and
multiplicative but with a zero in `Re s > 1`), bosonic versus fermionic local factors, and energy
conservation for multiplication, gcd/lcm but not addition.
-/

namespace ArithGraph

open Complex

/-- The combined statement of the hierarchy. -/
def HierarchyStatement : Prop :=
    ((∀ (a : ℕ → ℝ), (∀ n, 0 ≤ a n) → ∀ σ t : ℝ, Summable (fun n : ℕ => a n * (n : ℝ) ^ (-σ)) →
        ‖∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
          ∑' n : ℕ, a n * (n : ℝ) ^ (-σ)) ∧
      (∀ (b : ℕ → ℝ), (∀ n, 0 ≤ b n) → ∀ σ t : ℝ, Summable (fun n : ℕ => b n * (n : ℝ) ^ (-σ)) →
        0 ≤ 3 * reLogZ b σ 0 + 4 * reLogZ b σ t + reLogZ b σ (2 * t)) ∧
      ((∀ n, 0 ≤ counterWeight n) ∧
        (∀ {m n : ℕ}, Nat.Coprime m n → counterWeight (m * n) = counterWeight m * counterWeight n) ∧
        (1 : ℂ) + 3 * (2 : ℂ) ^ (-counter_s) = 0 ∧ 1 < counter_s.re) ∧
      ((∀ q : ℝ, 0 ≤ q → IsBosonicLocal (fun k => q ^ k)) ∧
        (∀ c : ℝ, 0 < c → ¬ IsBosonicLocal (fun k => if k = 0 then 1 else if k = 1 then c else 0))) ∧
      ((∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → walkLen (a * b) = walkLen a + walkLen b) ∧
        (∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 →
          walkLen (Nat.gcd a b) + walkLen (Nat.lcm a b) = walkLen a + walkLen b) ∧
        walkLen (1 + 1) ≠ walkLen 1 + walkLen 1))

theorem hierarchy : HierarchyStatement :=
  ⟨norm_dirichlet_le, mertens_nonneg,
    ⟨counterWeight_nonneg, @counterWeight_mul, counter_factor_zero, one_lt_counter_s_re⟩,
    ⟨geometric_bosonic, fermion_not_bosonic⟩,
    ⟨@walkLen_mul, @walkLen_gcd_add_lcm, walkLen_add_ne⟩⟩

end ArithGraph
