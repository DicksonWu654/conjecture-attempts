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

theorem signed_divisor_sum (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (hkn : k ∣ n) :
    (triangle n k : ℤ) =
      (Nat.gcd n 2 : ℤ) * (-1 : ℤ)^k * (Nat.totient (n / k) : ℤ) *
        Finset.sum (Nat.divisors k) (fun d =>
          (-1 : ℤ)^(k / d) * ((k / d : ℕ) : ℤ) * (Nat.totient (d * n / k) : ℤ)) := by
  sorry

theorem eq_zero_of_not_dvd (n k : ℕ) (hkn : ¬ k ∣ n) : triangle n k = 0 := by
  sorry

theorem signed_triangle (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    (triangle n k : ℤ) =
      (Nat.gcd n 2 : ℤ) * (-1 : ℤ)^k * (totientTriangle n k : ℤ) *
        Finset.sum (Nat.divisors k) (fun d =>
          (-1 : ℤ)^(k / d) * ((k / d : ℕ) : ℤ) * (totientTriangle (d * n) k : ℤ)) := by
  sorry

theorem zero_iff_counterexample : triangle 4 2 = 0 ∧ 2 ∣ (4 : ℕ) := by
  sorry

theorem zero_iff_false :
    ¬ ∀ n k : ℕ, 0 < n → 1 ≤ k → k ≤ n → (triangle n k = 0 ↔ ¬ k ∣ n) := by
  sorry

end A366561
