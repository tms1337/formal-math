/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import ShtukaHeight.Shadows.AbcSquarefree
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.Field.Basic

/-!
# abc holds for almost all triples (elementary, unconditional)

For a threshold `T`, call a coprime pair `(a, b)` with `c = a + b ≤ N` an
**exception** if `c > T · rad(abc)`.  We prove, with no hypothesis,

  `#exceptions ≤ 2 N² / (⌊√T⌋ + 1)`                (`card_exceptions_le`)

while there are about `(3/π²) N²` coprime pairs.  Taking `T = N^δ` the exceptions
are a vanishing fraction: abc in the form `c ≤ N^δ · rad(abc)` holds for almost
all triples, for every `δ > 0`.

Steps (all elementary):
1. An exception has `P(c) = c / rad c > T` (node ① in reverse).
2. Writing `c = m² · s` with `s` squarefree gives `m² ∣ c` and `P(c) ≤ m²`
   (`powerful_le_sq`), so `m² > T`, i.e. `m > ⌊√T⌋`.
3. At most `N / m²` numbers `≤ N` are divisible by `m²`; summing over
   `m ≥ ⌊√T⌋ + 1` telescopes (`1/m² ≤ 2(1/m − 1/(m+1))`) to `2N / (⌊√T⌋ + 1)`.
4. Each bad `c` carries at most `N` pairs `(a, c − a)`.

This does NOT prove abc: the exceptional set is small, not empty, and the bound
uses `N^δ` rather than `rad(abc)^ε`.  All theorems are gap-free (standard three axioms).
-/

namespace ShtukaHeight.Shadows

open ShtukaHeight.Conjecture Finset

/-- **Square divisor controls the powerful part.**  Every `n > 0` has a square divisor
`m²` with `P(n) = n / rad n ≤ m²`. -/
theorem powerful_le_sq {n : ℕ} (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ m ^ 2 ∣ n ∧ n / rad n ≤ m ^ 2 := by
  obtain ⟨s', m', h, hsf⟩ := Nat.sq_mul_squarefree_of_pos' hn
  refine ⟨m' + 1, Nat.succ_pos _, ⟨s' + 1, h.symm⟩, ?_⟩
  have hrads : rad (s' + 1) = s' + 1 := by
    have := Nat.prod_primeFactors_of_squarefree hsf
    simpa [rad] using this
  have hsdvd : s' + 1 ∣ n := ⟨(m' + 1) ^ 2, by rw [← h]; ring⟩
  have hsle : s' + 1 ≤ rad n := by
    have := rad_dvd_rad_of_dvd hsdvd hn.ne'
    rw [hrads] at this
    exact Nat.le_of_dvd (rad_pos n) this
  calc n / rad n ≤ n / (s' + 1) := Nat.div_le_div_left hsle (Nat.succ_pos _)
    _ = (m' + 1) ^ 2 := by rw [← h, Nat.mul_div_cancel _ (Nat.succ_pos _)]

/-- **Step 1.**  An exception to `c ≤ T · rad(abc)` has powerful part `> T`. -/
theorem exception_powerful {a b c T : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (hexc : T * rad (a * b * c) < c) : T < c / rad c := by
  by_contra h
  push Not at h
  have := abc_boundedPowerful ha hb hsum h
  omega

/-- The `c ≤ N` whose powerful part exceeds `T`. -/
def badC (N T : ℕ) : Finset ℕ := (Ioc 0 N).filter (fun c => T < c / rad c)

/-- **Step 2–3 (counting).**  `#badC ≤ Σ_{m ≤ N, m² > T} N / m²`. -/
theorem card_badC_le_sum (N T : ℕ) :
    (badC N T).card ≤ ∑ m ∈ (Ioc 0 N).filter (fun m => T < m ^ 2), N / m ^ 2 := by
  have hsub : badC N T ⊆ ((Ioc 0 N).filter (fun m => T < m ^ 2)).biUnion
      (fun m => (Ioc 0 N).filter (fun c => m ^ 2 ∣ c)) := by
    intro c hc
    simp only [badC, mem_filter, mem_Ioc] at hc
    obtain ⟨⟨hc0, hcN⟩, hT⟩ := hc
    obtain ⟨m, hm, hdvd, hle⟩ := powerful_le_sq hc0
    have hmc : m ^ 2 ≤ c := Nat.le_of_dvd hc0 hdvd
    have hmm : m ≤ m ^ 2 := by nlinarith
    simp only [mem_biUnion, mem_filter, mem_Ioc]
    exact ⟨m, ⟨⟨hm, by omega⟩, by omega⟩, ⟨hc0, hcN⟩, hdvd⟩
  calc (badC N T).card ≤ _ := card_le_card hsub
    _ ≤ ∑ m ∈ (Ioc 0 N).filter (fun m => T < m ^ 2),
          ((Ioc 0 N).filter (fun c => m ^ 2 ∣ c)).card := card_biUnion_le
    _ = ∑ m ∈ (Ioc 0 N).filter (fun m => T < m ^ 2), N / m ^ 2 := by
        refine sum_congr rfl fun m _ => ?_
        exact Nat.Ioc_filter_dvd_card_eq_div N (m ^ 2)

/-- Telescoping: `Σ_{M ≤ m < K} 1/m² ≤ 2 (1/M − 1/K)` for `1 ≤ M ≤ K`. -/
theorem sum_inv_sq_le {M : ℕ} (hM : 1 ≤ M) :
    ∀ K, M ≤ K → ∑ m ∈ Ico M K, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 * (1 / (M : ℝ) - 1 / (K : ℝ)) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hMK ih =>
    rw [sum_Ico_succ_top hMK]
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans hM hMK
    have hK0 : (0 : ℝ) < (K : ℝ) := by linarith
    have step : (1 : ℝ) / (K : ℝ) ^ 2 ≤ 2 * (1 / (K : ℝ) - 1 / ((K + 1 : ℕ) : ℝ)) := by
      push_cast
      rw [div_le_iff₀ (by positivity)]
      have : 1 / (K : ℝ) - 1 / ((K : ℝ) + 1) = 1 / ((K : ℝ) * ((K : ℝ) + 1)) := by
        field_simp; ring
      rw [this, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    linarith

/-- **Step 3 (real bound).**  `#badC ≤ 2N / (⌊√T⌋ + 1)`. -/
theorem card_badC_le (N T : ℕ) :
    ((badC N T).card : ℝ) ≤ 2 * (N : ℝ) / ((Nat.sqrt T + 1 : ℕ) : ℝ) := by
  set M := Nat.sqrt T + 1 with hMdef
  have hM : 1 ≤ M := by omega
  have hsub : (Ioc 0 N).filter (fun m => T < m ^ 2) ⊆ Ico M (N + 1) := by
    intro m hm
    simp only [mem_filter, mem_Ioc] at hm
    simp only [mem_Ico]
    refine ⟨?_, by omega⟩
    have : Nat.sqrt T < m := Nat.sqrt_lt'.mpr hm.2
    omega
  have h1 := card_badC_le_sum N T
  have h1' : ((badC N T).card : ℝ) ≤
      ∑ m ∈ (Ioc 0 N).filter (fun m => T < m ^ 2), ((N / m ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h2 : ∑ m ∈ (Ioc 0 N).filter (fun m => T < m ^ 2), ((N / m ^ 2 : ℕ) : ℝ) ≤
      ∑ m ∈ Ico M (N + 1), (N : ℝ) * (1 / (m : ℝ) ^ 2) := by
    calc _ ≤ ∑ m ∈ (Ioc 0 N).filter (fun m => T < m ^ 2), (N : ℝ) * (1 / (m : ℝ) ^ 2) := by
          refine sum_le_sum fun m _ => ?_
          calc ((N / m ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / ((m ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
            _ = (N : ℝ) * (1 / (m : ℝ) ^ 2) := by push_cast; ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h3 : ∑ m ∈ Ico M (N + 1), (N : ℝ) * (1 / (m : ℝ) ^ 2) ≤ (N : ℝ) * (2 / (M : ℝ)) := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hMN : M ≤ N + 1
    · have := sum_inv_sq_le hM (N + 1) hMN
      have hpos : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
      have e : 2 * (1 / (M : ℝ)) = 2 / (M : ℝ) := by ring
      linarith
    · rw [Ico_eq_empty_of_le (by omega)]; simp; positivity
  calc ((badC N T).card : ℝ) ≤ _ := h1'
    _ ≤ _ := h2
    _ ≤ (N : ℝ) * (2 / (M : ℝ)) := h3
    _ = 2 * (N : ℝ) / (M : ℝ) := by ring

/-- The exceptional coprime pairs with `a + b ≤ N` and `c > T · rad(abc)`. -/
def exceptionPairs (N T : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioc 0 N) ×ˢ (Ioc 0 N)).filter (fun p => p.1 + p.2 ≤ N ∧ Nat.Coprime p.1 p.2 ∧
    T * rad (p.1 * p.2 * (p.1 + p.2)) < p.1 + p.2)

/-- **Step 4.**  Each bad `c` carries at most `N` exceptional pairs. -/
theorem card_exceptionPairs_le_mul (N T : ℕ) :
    (exceptionPairs N T).card ≤ (badC N T).card * N := by
  have hmaps : ∀ p ∈ exceptionPairs N T, (p.1 + p.2, p.1) ∈ badC N T ×ˢ Ioc 0 N := by
    intro p hp
    simp only [exceptionPairs, mem_filter, mem_product, mem_Ioc] at hp
    obtain ⟨⟨⟨ha0, haN⟩, ⟨hb0, hbN⟩⟩, hsum, -, hexc⟩ := hp
    simp only [mem_product, badC, mem_filter, mem_Ioc]
    exact ⟨⟨⟨by omega, hsum⟩, exception_powerful ha0 hb0 rfl hexc⟩, ha0, haN⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.1 + p.2, p.1)) (exceptionPairs N T) := by
    intro p _ q _ hpq
    simp only [Prod.mk.injEq] at hpq
    ext <;> omega
  calc (exceptionPairs N T).card ≤ (badC N T ×ˢ Ioc 0 N).card :=
        card_le_card_of_injOn _ hmaps hinj
    _ = (badC N T).card * N := by rw [card_product, Nat.card_Ioc, Nat.sub_zero]

/-- **abc for almost all triples (unconditional).**
`#{coprime (a,b) : a + b ≤ N, c > T·rad(abc)} ≤ 2 N² / (⌊√T⌋ + 1)`. -/
theorem card_exceptions_le (N T : ℕ) :
    ((exceptionPairs N T).card : ℝ) ≤ 2 * (N : ℝ) ^ 2 / ((Nat.sqrt T + 1 : ℕ) : ℝ) := by
  have h1 : ((exceptionPairs N T).card : ℝ) ≤ ((badC N T).card : ℝ) * (N : ℝ) := by
    exact_mod_cast card_exceptionPairs_le_mul N T
  have h2 := card_badC_le N T
  have hM : (0 : ℝ) < ((Nat.sqrt T + 1 : ℕ) : ℝ) := by positivity
  calc ((exceptionPairs N T).card : ℝ) ≤ ((badC N T).card : ℝ) * (N : ℝ) := h1
    _ ≤ 2 * (N : ℝ) / ((Nat.sqrt T + 1 : ℕ) : ℝ) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 * (N : ℝ) ^ 2 / ((Nat.sqrt T + 1 : ℕ) : ℝ) := by ring

/-- Non-vacuity: `1 + 8 = 9` is an exception at `T = 1` (`9 > 1 · rad 72 = 6`), so the
exceptional set is genuinely nonempty and the bound is not about an empty set. -/
theorem exceptionPairs_nonempty : (1, 8) ∈ exceptionPairs 9 1 := by
  have hR : rad (1 * 8 * (1 + 8)) = 6 := by
    have h9 : rad 9 = 3 := by
      rw [rad, show (9 : ℕ) = 3 ^ 2 by norm_num,
        Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]; rfl
    have h8 : rad 8 = 2 := by
      rw [rad, show (8 : ℕ) = 2 ^ 3 by norm_num,
        Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]; rfl
    have h1 : rad 1 = 1 := by simp [rad]
    have hc18 : Nat.Coprime (1 * 8) 9 := by decide
    rw [show 1 + 8 = 9 by rfl, rad_mul_coprime hc18, rad_mul_coprime (Nat.coprime_one_left 8),
      h1, h8, h9]
  simp only [exceptionPairs, mem_filter, mem_product, mem_Ioc]
  refine ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num,
    Nat.coprime_one_left 8, ?_⟩
  rw [hR]; norm_num

end ShtukaHeight.Shadows
