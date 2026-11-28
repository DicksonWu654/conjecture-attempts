module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section

open Finset

def coprimeThroughSigma (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (Finset.sum (Nat.divisors n) id)).filter
    (fun j => Nat.Coprime j n)).card
