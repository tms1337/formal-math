import Mathlib

/-!
# A linear recurrence is a walk count

The Fibonacci graph has adjacency matrix `!![1, 1; 1, 0]`; the number of walks of length `n`
from node `0` to node `1` is `fib n`.
-/

namespace ArithGraph

/-- Adjacency matrix of the Fibonacci graph. -/
def fibM : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

theorem fibM_pow_succ (n : ℕ) : fibM ^ (n + 1) =
    !![(Nat.fib (n + 2) : ℤ), Nat.fib (n + 1); Nat.fib (n + 1), Nat.fib n] := by
  induction n with
  | zero => simp [fibM]
  | succ n ih =>
    rw [pow_succ, ih, fibM]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two] <;> ring

theorem fib_eq_walks (n : ℕ) : (fibM ^ n) 0 1 = (Nat.fib n : ℤ) := by
  cases n with
  | zero => simp
  | succ n => rw [fibM_pow_succ]; simp

end ArithGraph
