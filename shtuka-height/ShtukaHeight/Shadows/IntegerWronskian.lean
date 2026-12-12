/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import ShtukaHeight.Shadows.QualityBank
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD

/-!
# Option 4: the integer Wronskian, and exactly where it breaks

The polynomial proof of Mason–Stothers (`Polynomial.abc`, see `PolynomialAbc.lean`)
uses the Wronskian `W = a b' - a' b`.  Two facts drive it:

* every repeated factor `p^e ∥ a` (resp. `b`) gives `p^(e-1) ∣ W`;
* since `(a + b)' = a' + b'`, also `W = a c' - a' c`, so repeated factors of `c`
  divide `W` too.

Hence `∏ (powerful parts) ∣ W`, and `deg W < deg a + deg b` closes the argument.

This file ports the argument to `ℕ` with the **arithmetic derivative**
`D n = ∑_{p ∣ n} v_p(n) · (n / p)` (`arithDeriv`; Mathlib has none), which satisfies
`D p = 1` for primes and the Leibniz rule `D (m n) = D m · n + m · D n`
(`arithDeriv_mul`, for all `m n`).

What survives:
* `powerful_dvd_arithDeriv` : `n / rad n ∣ D n` (repeated factors divide `D n`);
* `powerful_mul_dvd_intWronskian` : `P(a) · P(b) ∣ W(a,b)`, where
  `W(a,b) = a · D b - D a · b ∈ ℤ` and `P(n) = n / rad n` is the powerful part.

What breaks — **the precise breakdown point**:
* `D` is not additive (`arithDeriv_not_additive`; `1 + 8 = 9` but `D 1 + D 8 = 12 ≠ 6 = D 9`);
* in fact `W(a,c) - W(a,b) = a · (D c - D a - D b)` (`intWronskian_sub`), so
  `W(a,c) = W(a,b)` **iff** the triple is additive (`intWronskian_eq_iff`);
* and the conclusion itself fails without additivity: for `1 + 3 = 4`,
  `P(1) P(3) P(4) = 2 ∤ 1 = W(1,3)` (`powerful3_not_dvd_intWronskian_one_three`).

What the argument still proves, on **additive triples** (`D c = D a + D b`) with
`W ≠ 0`:
* `P(a) P(b) P(c) ∣ W(a,b)`  (`powerful3_dvd_intWronskian_of_additive`);
* `a b c ≤ |W| · rad(abc)`   (`additive_triple_le_wronskian`);
* `2 c ≤ max(Ω a, Ω b) · rad(abc)` and `2 c ≤ log₂ c · rad(abc)`
  (`additive_triple_abc_Omega`, `additive_triple_abc_log`),
  i.e. abc with a logarithmic constant, **restricted to additive triples**.

The restriction is the whole point: additivity of `D` is an extra arithmetic
coincidence, not a consequence of `a + b = c`, and nothing here controls the
defect `D c - D a - D b` for a general triple.  None of this says anything about
`AbcConjecture` (OPEN), which is never asserted.  Non-vacuity: `11 + 14 = 25` is an
additive coprime triple with `W = 85 ≠ 0` and `c = 25` not squarefree
(`additive_triple_sat`).  `W` *can* vanish on coprime pairs (`intWronskian_four_27`),
which is why `W ≠ 0` is a genuine hypothesis; when it vanishes, `a ∣ D a` and
`b ∣ D b` (`dvd_arithDeriv_of_intWronskian_eq_zero`).

All results are gap-free `theorem`s (standard three axioms).
-/

namespace ShtukaHeight.Shadows

open ShtukaHeight.Conjecture
open scoped ArithmeticFunction.Omega

/-! ## The arithmetic derivative -/

/-- The **arithmetic derivative** `D n = ∑_{p ∣ n} v_p(n) · (n / p)`.
`D 0 = D 1 = 0`, `D p = 1` for primes, and `D` obeys the Leibniz rule. -/
def arithDeriv (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

@[simp] theorem arithDeriv_zero : arithDeriv 0 = 0 := by simp [arithDeriv]

@[simp] theorem arithDeriv_one : arithDeriv 1 = 0 := by simp [arithDeriv]

/-- `D (p ^ k) = k · p ^ (k - 1)`. -/
theorem arithDeriv_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    arithDeriv (p ^ k) = k * p ^ (k - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [arithDeriv, Nat.primeFactors_prime_pow hk.ne' hp, Finset.sum_singleton,
    hp.factorization_pow, Finsupp.single_eq_same]
  congr 1
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  simp

/-- `D p = 1` for a prime `p`. -/
theorem arithDeriv_prime {p : ℕ} (hp : p.Prime) : arithDeriv p = 1 := by
  simpa using arithDeriv_prime_pow hp 1

/-- **Leibniz rule** (for all `m n`, no coprimality needed):
`D (m n) = D m · n + m · D n`. -/
theorem arithDeriv_mul (m n : ℕ) :
    arithDeriv (m * n) = arithDeriv m * n + m * arithDeriv n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  have hsplit : ∀ p ∈ (m * n).primeFactors,
      (m * n).factorization p * (m * n / p)
        = m.factorization p * (m * n / p) + n.factorization p * (m * n / p) := by
    intro p _
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, add_mul]
  rw [arithDeriv, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [arithDeriv, Finset.sum_mul]
    rw [← Finset.sum_subset (Nat.primeFactors_mono (dvd_mul_right m n) hmn) ?_]
    · apply Finset.sum_congr rfl
      intro p hp
      have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      rw [mul_assoc, Nat.div_mul_right_comm hpm]
    · intro p _ hp
      have : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [this]
  · rw [arithDeriv, Finset.mul_sum]
    rw [← Finset.sum_subset (Nat.primeFactors_mono (dvd_mul_left n m) hmn) ?_]
    · apply Finset.sum_congr rfl
      intro p hp
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      rw [Nat.mul_div_assoc m hpn]
      ring
    · intro p _ hp
      have : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [this]

/-! ## Item 1: the powerful part divides the derivative -/

/-- **Repeated factors divide the derivative.**  `n / rad n ∣ D n` for every `n`
(the integer shadow of "`p^e ∥ f` ⟹ `p^(e-1) ∣ f'`"). -/
theorem powerful_dvd_arithDeriv (n : ℕ) : n / rad n ∣ arithDeriv n := by
  apply Finset.dvd_sum
  intro p hp
  apply Dvd.dvd.mul_left
  have hpr : p ∣ rad n := by
    simpa [rad] using Finset.dvd_prod_of_mem (f := id) hp
  exact Nat.div_dvd_div_left (rad_dvd n) hpr

/-! ## Item 2: the integer Wronskian -/

/-- The **integer Wronskian** `W(a,b) = a · D b - D a · b ∈ ℤ`. -/
def intWronskian (a b : ℕ) : ℤ :=
  (a : ℤ) * (arithDeriv b : ℤ) - (arithDeriv a : ℤ) * (b : ℤ)

/-- **Wronskian divisibility** (unconditional): `P(a) · P(b) ∣ W(a,b)`, where
`P(n) = n / rad n`.  Each of the two terms of `W` is divisible by `P(a) P(b)`. -/
theorem powerful_mul_dvd_intWronskian (a b : ℕ) :
    (((a / rad a) * (b / rad b) : ℕ) : ℤ) ∣ intWronskian a b := by
  unfold intWronskian
  apply dvd_sub
  · exact_mod_cast Nat.mul_dvd_mul (Nat.div_dvd_of_dvd (rad_dvd a)) (powerful_dvd_arithDeriv b)
  · exact_mod_cast Nat.mul_dvd_mul (powerful_dvd_arithDeriv a) (Nat.div_dvd_of_dvd (rad_dvd b))

/-! ## Item 3: the breakdown point -/

/-- **The Wronskian-swap defect.**  For `a + b = c`,
`W(a,c) - W(a,b) = a · (D c - D a - D b)`.  Over `k[X]` the right side is `0`. -/
theorem intWronskian_sub {a b c : ℕ} (hsum : a + b = c) :
    intWronskian a c - intWronskian a b
      = (a : ℤ) * ((arithDeriv c : ℤ) - arithDeriv a - arithDeriv b) := by
  subst hsum
  unfold intWronskian
  push_cast
  ring

/-- `W(a,c) = W(a,b)` (the identity that drives Mason–Stothers) holds **iff** the
triple is additive, `D c = D a + D b` (for `a ≠ 0`). -/
theorem intWronskian_eq_iff {a b c : ℕ} (ha : a ≠ 0) (hsum : a + b = c) :
    intWronskian a c = intWronskian a b ↔ arithDeriv c = arithDeriv a + arithDeriv b := by
  have h := intWronskian_sub hsum
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha
  constructor
  · intro heq
    rw [heq, sub_self] at h
    have h2 := (mul_eq_zero.mp h.symm).resolve_left ha'
    omega
  · intro hadd
    have h2 : (arithDeriv c : ℤ) - arithDeriv a - arithDeriv b = 0 := by
      rw [hadd]; push_cast; ring
    rw [h2, mul_zero] at h
    exact sub_eq_zero.mp h

theorem arithDeriv_four : arithDeriv 4 = 4 := by
  simpa using arithDeriv_prime_pow Nat.prime_two 2

theorem arithDeriv_eight : arithDeriv 8 = 12 := by
  simpa using arithDeriv_prime_pow Nat.prime_two 3

theorem arithDeriv_nine : arithDeriv 9 = 6 := by
  simpa using arithDeriv_prime_pow Nat.prime_three 2

/-- **`D` is not additive.** -/
theorem arithDeriv_not_additive :
    ¬ ∀ a b : ℕ, arithDeriv (a + b) = arithDeriv a + arithDeriv b := by
  intro h
  have h18 := h 1 8
  rw [show (1 : ℕ) + 8 = 9 from rfl, arithDeriv_nine, arithDeriv_one, arithDeriv_eight] at h18
  omega

/-- **Explicit instance**: `1 + 8 = 9` is a coprime triple with `D 1 = 0`, `D 8 = 12`,
`D 9 = 6`, so `D 1 + D 8 ≠ D 9`, and correspondingly `W(1,8) = 12 ≠ 6 = W(1,9)`. -/
theorem arithDeriv_nonadditive_instance :
    1 + 8 = 9 ∧ Nat.Coprime 1 8 ∧ arithDeriv 1 = 0 ∧ arithDeriv 8 = 12 ∧
      arithDeriv 9 = 6 ∧ arithDeriv 1 + arithDeriv 8 ≠ arithDeriv 9 ∧
      intWronskian 1 8 = 12 ∧ intWronskian 1 9 = 6 ∧ intWronskian 1 9 ≠ intWronskian 1 8 := by
  refine ⟨rfl, Nat.coprime_one_left 8, arithDeriv_one, arithDeriv_eight, arithDeriv_nine,
    by rw [arithDeriv_one, arithDeriv_eight, arithDeriv_nine]; norm_num, ?_, ?_, ?_⟩
  · simp [intWronskian, arithDeriv_eight]
  · simp [intWronskian, arithDeriv_nine]
  · simp [intWronskian, arithDeriv_eight, arithDeriv_nine]

/-- **The conclusion genuinely fails without additivity.**  For the coprime triple
`1 + 3 = 4`: `P(1) P(3) P(4) = 2`, but `W(1,3) = 1`. -/
theorem powerful3_not_dvd_intWronskian_one_three :
    1 + 3 = 4 ∧ Nat.Coprime 1 3 ∧ arithDeriv 4 ≠ arithDeriv 1 + arithDeriv 3 ∧
      ¬ (((1 / rad 1) * (3 / rad 3) * (4 / rad 4) : ℕ) : ℤ) ∣ intWronskian 1 3 := by
  have h3 : rad 3 = 3 := by simpa using rad_prime_pow Nat.prime_three one_ne_zero
  have h4 : rad 4 = 2 := by simpa using rad_prime_pow Nat.prime_two two_ne_zero
  have hd3 : arithDeriv 3 = 1 := arithDeriv_prime Nat.prime_three
  refine ⟨rfl, Nat.coprime_one_left 3, ?_, ?_⟩
  · rw [arithDeriv_four, arithDeriv_one, hd3]; norm_num
  · have h1 : rad 1 = 1 := by simp [rad]
    rw [h1, h3, h4]
    simp [intWronskian, hd3]

/-! ## Item 4: what survives on additive triples -/

/-- **Additive-triple divisibility.**  If `a + b = c`, `gcd(a,b) = 1` and
`D c = D a + D b`, then `P(a) · P(b) · P(c) ∣ W(a,b)` — the exact integer analogue
of the Mason–Stothers divisibility. -/
theorem powerful3_dvd_intWronskian_of_additive {a b c : ℕ} (hsum : a + b = c)
    (hab : Nat.Coprime a b) (hadd : arithDeriv c = arithDeriv a + arithDeriv b) :
    (((a / rad a) * (b / rad b) * (c / rad c) : ℕ) : ℤ) ∣ intWronskian a b := by
  rcases eq_or_ne a 0 with rfl | ha
  · -- `a = 0` forces `b = 1` (coprime), so `P(0)=0`, `W(0,b) = 0`
    simp [intWronskian]
  have h1 := powerful_mul_dvd_intWronskian a b
  have h2 : ((c / rad c : ℕ) : ℤ) ∣ intWronskian a b := by
    rw [← (intWronskian_eq_iff ha hsum).mpr hadd]
    unfold intWronskian
    apply dvd_sub
    · exact Dvd.dvd.mul_left (by exact_mod_cast powerful_dvd_arithDeriv c) _
    · exact Dvd.dvd.mul_left (by exact_mod_cast Nat.div_dvd_of_dvd (rad_dvd c)) _
  have habc : Nat.Coprime (a * b) c :=
    Nat.coprime_mul_iff_left.mpr ⟨coprime_a_c hsum hab, coprime_b_c hsum hab⟩
  have hcop : Nat.Coprime ((a / rad a) * (b / rad b)) (c / rad c) :=
    Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd (rad_dvd c))
      (Nat.Coprime.coprime_dvd_left
        (Nat.mul_dvd_mul (Nat.div_dvd_of_dvd (rad_dvd a)) (Nat.div_dvd_of_dvd (rad_dvd b)))
        habc)
  rw [Int.natCast_dvd] at h1 h2 ⊢
  exact hcop.mul_dvd_of_dvd_of_dvd h1 h2

/-- `|W(a,b)| ≤ max(a · D b, D a · b)` (both terms of `W` are nonnegative). -/
theorem intWronskian_natAbs_le (a b : ℕ) :
    (intWronskian a b).natAbs ≤ max (a * arithDeriv b) (arithDeriv a * b) := by
  have e : intWronskian a b = ((a * arithDeriv b : ℕ) : ℤ) - ((arithDeriv a * b : ℕ) : ℤ) := by
    unfold intWronskian; push_cast; rfl
  rw [e]
  generalize a * arithDeriv b = x
  generalize arithDeriv a * b = y
  omega

/-- `2 · D n ≤ Ω(n) · n`: each term `v_p(n) · (n/p)` is at most `v_p(n) · n / 2`. -/
theorem two_mul_arithDeriv_le (n : ℕ) : 2 * arithDeriv n ≤ Ω n * n := by
  rw [arithDeriv, Finset.mul_sum, ArithmeticFunction.cardFactors_eq_sum_factorization,
    Finsupp.sum, Nat.support_factorization, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have h : 2 * (n / p) ≤ n :=
    le_trans (Nat.mul_le_mul_right _ hp2) (Nat.mul_div_le n p)
  calc 2 * (n.factorization p * (n / p)) = n.factorization p * (2 * (n / p)) := by ring
    _ ≤ n.factorization p * n := Nat.mul_le_mul_left _ h

/-- `2 ^ Ω(n) ≤ n` for `n ≠ 0`. -/
theorem two_pow_cardFactors_le {n : ℕ} (hn : n ≠ 0) : 2 ^ Ω n ≤ n := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Finsupp.prod,
    ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod' 
  intro p hp
  exact Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _

/-- `Ω(n) ≤ log₂ n` for `n ≠ 0`. -/
theorem cardFactors_le_log {n : ℕ} (hn : n ≠ 0) : Ω n ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le one_lt_two (two_pow_cardFactors_le hn)

/-- **Additive-triple bound against the Wronskian.**  For an additive coprime triple
with `W(a,b) ≠ 0`:  `a b c ≤ |W(a,b)| · rad(abc)`. -/
theorem additive_triple_le_wronskian {a b c : ℕ} (hsum : a + b = c)
    (hab : Nat.Coprime a b) (hadd : arithDeriv c = arithDeriv a + arithDeriv b)
    (hW : intWronskian a b ≠ 0) :
    a * b * c ≤ (intWronskian a b).natAbs * rad (a * b * c) := by
  have hd := powerful3_dvd_intWronskian_of_additive hsum hab hadd
  rw [Int.natCast_dvd] at hd
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hW) hd
  have e : a * b * c = (a / rad a) * (b / rad b) * (c / rad c) * rad (a * b * c) := by
    rw [rad_abc_split hsum hab]
    calc a * b * c = (a / rad a * rad a) * (b / rad b * rad b) * (c / rad c * rad c) := by
          rw [powerful_mul_rad, powerful_mul_rad, powerful_mul_rad]
      _ = _ := by ring
  calc a * b * c = _ := e
    _ ≤ _ := Nat.mul_le_mul_right _ hle

/-- **abc with a logarithmic constant, on additive triples only** (`Ω` form).
For `0 < a, b`, `a + b = c`, `gcd(a,b) = 1`, `D c = D a + D b` and `W(a,b) ≠ 0`:
`2 c ≤ max(Ω a, Ω b) · rad(abc)`. -/
theorem additive_triple_abc_Omega {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (hab : Nat.Coprime a b) (hadd : arithDeriv c = arithDeriv a + arithDeriv b)
    (hW : intWronskian a b ≠ 0) :
    2 * c ≤ max (Ω a) (Ω b) * rad (a * b * c) := by
  set M := max (Ω a) (Ω b)
  set R := rad (a * b * c)
  have h1 := additive_triple_le_wronskian hsum hab hadd hW
  have h2 := intWronskian_natAbs_le a b
  have hDa := two_mul_arithDeriv_le a
  have hDb := two_mul_arithDeriv_le b
  have hMa : Ω a ≤ M := le_max_left _ _
  have hMb : Ω b ≤ M := le_max_right _ _
  -- `2 · max(a D b, D a b) ≤ a b M`
  have h3 : 2 * max (a * arithDeriv b) (arithDeriv a * b) ≤ a * b * M := by
    rcases le_total (a * arithDeriv b) (arithDeriv a * b) with h | h
    · rw [max_eq_right h]
      calc 2 * (arithDeriv a * b) = (2 * arithDeriv a) * b := by ring
        _ ≤ (Ω a * a) * b := Nat.mul_le_mul_right _ hDa
        _ ≤ (M * a) * b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hMa)
        _ = a * b * M := by ring
    · rw [max_eq_left h]
      calc 2 * (a * arithDeriv b) = a * (2 * arithDeriv b) := by ring
        _ ≤ a * (Ω b * b) := Nat.mul_le_mul_left _ hDb
        _ ≤ a * (M * b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hMb)
        _ = a * b * M := by ring
  have h4 : a * b * (2 * c) ≤ a * b * (M * R) := by
    calc a * b * (2 * c) = 2 * (a * b * c) := by ring
      _ ≤ 2 * ((intWronskian a b).natAbs * R) := Nat.mul_le_mul_left _ h1
      _ ≤ 2 * (max (a * arithDeriv b) (arithDeriv a * b) * R) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
      _ = (2 * max (a * arithDeriv b) (arithDeriv a * b)) * R := by ring
      _ ≤ (a * b * M) * R := Nat.mul_le_mul_right _ h3
      _ = a * b * (M * R) := by ring
  exact Nat.le_of_mul_le_mul_left h4 (Nat.mul_pos ha hb)

/-- **abc with a logarithmic constant, on additive triples only** (`log` form):
`2 c ≤ log₂ c · rad(abc)` under the same hypotheses. -/
theorem additive_triple_abc_log {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (hab : Nat.Coprime a b) (hadd : arithDeriv c = arithDeriv a + arithDeriv b)
    (hW : intWronskian a b ≠ 0) :
    2 * c ≤ Nat.log 2 c * rad (a * b * c) := by
  have h := additive_triple_abc_Omega ha hb hsum hab hadd hW
  have hM : max (Ω a) (Ω b) ≤ Nat.log 2 c := by
    apply max_le
    · exact (cardFactors_le_log ha.ne').trans (Nat.log_mono_right (by omega))
    · exact (cardFactors_le_log hb.ne').trans (Nat.log_mono_right (by omega))
  exact h.trans (Nat.mul_le_mul_right _ hM)

/-- **The degenerate case `W = 0`.**  For coprime `a, b`, `W(a,b) = 0` forces
`a ∣ D a` and `b ∣ D b` (equal logarithmic derivatives). -/
theorem dvd_arithDeriv_of_intWronskian_eq_zero {a b : ℕ} (hab : Nat.Coprime a b)
    (hW : intWronskian a b = 0) : a ∣ arithDeriv a ∧ b ∣ arithDeriv b := by
  have e : a * arithDeriv b = arithDeriv a * b := by
    unfold intWronskian at hW
    exact_mod_cast sub_eq_zero.mp hW
  refine ⟨?_, ?_⟩
  · exact hab.dvd_of_dvd_mul_right ⟨arithDeriv b, by rw [← e]⟩
  · exact hab.symm.dvd_of_dvd_mul_right ⟨arithDeriv a, by rw [mul_comm, e, mul_comm]⟩

/-- `W` can vanish on a coprime pair: `D 4 = 4`, `D 27 = 27`, so `W(4,27) = 0`.
(`4 + 27 = 31` is not additive; this is why `W ≠ 0` is a real hypothesis.) -/
theorem intWronskian_four_27 : Nat.Coprime 4 27 ∧ intWronskian 4 27 = 0 := by
  have h27 : arithDeriv 27 = 27 := by simpa using arithDeriv_prime_pow Nat.prime_three 3
  refine ⟨by norm_num, ?_⟩
  simp [intWronskian, arithDeriv_four, h27]

/-! ## Item 5: non-vacuity -/

/-- **Non-vacuity** of the additive-triple theorems, beyond squarefree:
`11 + 14 = 25` is coprime and additive (`D 11 = 1`, `D 14 = 9`, `D 25 = 10`),
`W(11,14) = 85 ≠ 0`, `c = 25` has powerful part `5 > 1`, and `5 ∣ 85`. -/
theorem additive_triple_sat :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
      arithDeriv c = arithDeriv a + arithDeriv b ∧ intWronskian a b ≠ 0 ∧
      intWronskian a b = 85 ∧ c / rad c = 5 ∧ ¬ Squarefree c := by
  have p11 : Nat.Prime 11 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have h11 : arithDeriv 11 = 1 := arithDeriv_prime p11
  have h14 : arithDeriv 14 = 9 := by
    have := arithDeriv_mul 2 7
    rw [arithDeriv_prime Nat.prime_two, arithDeriv_prime p7] at this
    simpa using this
  have h25 : arithDeriv 25 = 10 := by simpa using arithDeriv_prime_pow p5 2
  have hr25 : rad 25 = 5 := by simpa using rad_prime_pow p5 two_ne_zero
  have hW : intWronskian 11 14 = 85 := by
    simp [intWronskian, h11, h14]
  refine ⟨11, 14, 25, by norm_num, by norm_num, rfl, by norm_num, by rw [h11, h14, h25],
    by rw [hW]; norm_num, hW, by rw [hr25], ?_⟩
  intro h
  have h5 : IsUnit (5 : ℕ) := h 5 (by norm_num)
  rw [Nat.isUnit_iff] at h5
  norm_num at h5

/-- The conclusions on the witness, explicitly: `P(11) P(14) P(25) = 5 ∣ 85 = W`, and
`2 · 25 ≤ log₂ 25 · rad(11 · 14 · 25)`. -/
theorem additive_triple_sat_conclusions :
    ((11 / rad 11 * (14 / rad 14) * (25 / rad 25) : ℕ) : ℤ) ∣ intWronskian 11 14 ∧
      2 * 25 ≤ Nat.log 2 25 * rad (11 * 14 * 25) := by
  have p11 : Nat.Prime 11 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have h11 : arithDeriv 11 = 1 := arithDeriv_prime p11
  have h14 : arithDeriv 14 = 9 := by
    have := arithDeriv_mul 2 7
    rw [arithDeriv_prime Nat.prime_two, arithDeriv_prime p7] at this
    simpa using this
  have h25 : arithDeriv 25 = 10 := by simpa using arithDeriv_prime_pow p5 2
  have hadd : arithDeriv 25 = arithDeriv 11 + arithDeriv 14 := by rw [h11, h14, h25]
  have hW : intWronskian 11 14 ≠ 0 := by simp [intWronskian, h11, h14]
  exact ⟨powerful3_dvd_intWronskian_of_additive rfl (by norm_num) hadd,
    additive_triple_abc_log (by norm_num) (by norm_num) rfl (by norm_num) hadd hW⟩

end ShtukaHeight.Shadows
