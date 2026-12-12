import ArithGraph.L0_Prelude.FibWalk
/-! Frozen red test for node `FibWalk`. -/
open ArithGraph

#print axioms ArithGraph.fibM_pow_succ
#print axioms ArithGraph.fib_eq_walks

-- contract
example : fibM = !![1, 1; 1, 0] := rfl
example : ∀ n : ℕ, fibM ^ (n + 1) =
    !![(Nat.fib (n + 2) : ℤ), Nat.fib (n + 1); Nat.fib (n + 1), Nat.fib n] := fibM_pow_succ
example : ∀ n : ℕ, (fibM ^ n) 0 1 = (Nat.fib n : ℤ) := fib_eq_walks

-- NONVAC: n = 0 is covered (the empty walk)
example : (fibM ^ 0) 0 1 = 0 := by rw [fib_eq_walks]; rfl

-- WITNESS: walks of length 10 from 0 to 1 in the Fibonacci graph
example : (fibM ^ 10) 0 1 = 55 := by rw [fib_eq_walks]; rfl
