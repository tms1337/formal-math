/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import ShtukaHeight.Conjecture.Statements

/-!
# Basic lemmas about the radical `rad`

`ShtukaHeight.Conjecture.rad n = n.primeFactors.prod id` is the product of the
distinct prime factors of `n`.  This file records its elementary, gap-free
properties, used wherever the radical appears in the statement of
`AbcConjecture`.

All proofs rely only on standard Mathlib API for `Nat.primeFactors`:
* `Nat.prod_primeFactors_dvd`     — the radical divides `n`;
* `Nat.prime_of_mem_primeFactors` — every element of `primeFactors` is prime;
* `Nat.Coprime.primeFactors_mul`  — prime factors of a coprime product split;
* `Nat.Coprime.disjoint_primeFactors` — those two prime-factor sets are disjoint.
-/

namespace ShtukaHeight.Conjecture

/-- The radical of `n` divides `n`.  (Holds for every `n`: for `n = 0` this is
`1 ∣ 0`, since `rad 0 = 1`.) -/
theorem rad_dvd (n : ℕ) : rad n ∣ n := by
  simpa [rad] using Nat.prod_primeFactors_dvd n

/-- The radical is always positive: it is a product of primes (and the empty
product `1` when `n ≤ 1`). -/
theorem rad_pos (n : ℕ) : 0 < rad n := by
  rw [rad]
  refine Finset.prod_pos ?_
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).pos

/-- The radical is never zero. -/
theorem rad_ne_zero (n : ℕ) : rad n ≠ 0 :=
  (rad_pos n).ne'

/-- For `n ≠ 0`, the radical is at most `n` (it divides `n`). -/
theorem rad_le_self {n : ℕ} (hn : n ≠ 0) : rad n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (rad_dvd n)

/-- The radical is multiplicative on coprime arguments. -/
theorem rad_mul_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    rad (m * n) = rad m * rad n := by
  rw [rad, rad, rad, h.primeFactors_mul,
    Finset.prod_union h.disjoint_primeFactors]

end ShtukaHeight.Conjecture
