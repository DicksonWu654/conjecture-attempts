module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section

open Finset

def coprimeThroughSigma (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (Finset.sum (Nat.divisors n) id)).filter
    (fun j => Nat.Coprime j n)).card

namespace A074882

theorem a074882 :
    ∀ n p q : ℕ, 0 < n → Nat.Prime p → Nat.Prime q → p ≠ q →
      p ∣ n → q ∣ n → coprimeThroughSigma n < n := by
  sorry

end A074882
