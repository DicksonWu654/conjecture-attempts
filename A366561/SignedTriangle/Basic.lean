module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Int.Basic

@[expose] public section

open Finset

namespace A366561

def triangle (n k : ℕ) : ℕ :=
  ∑ y ∈ Icc 1 n, ∑ x ∈ Icc 1 n,
    if Int.gcd ((x : ℤ)^2 - (y : ℤ)^2) (n : ℤ) = k then 1 else 0

def totientTriangle (n k : ℕ) : ℕ :=
  if k ∣ n then Nat.totient (n / k) else 0

end A366561
