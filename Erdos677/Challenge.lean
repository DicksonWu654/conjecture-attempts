/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace Finset

def lcmInterval {α : Type*} [CommSemiring α] [NormalizedGCDMonoid α]
    [Preorder α] [LocallyFiniteOrder α] (n k : α) : α := (Finset.Ioc n (n + k)).lcm id

end Finset

namespace Erdos677

open Finset

def EarlyPower (n k : ℕ) : Prop :=
  ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e ∈ Ioc n (n + k)

def DoubledPair (m n k : ℕ) : Prop :=
  ∃ u : ℕ, u ∈ Ioc n (n + k) ∧ 2 * u ∈ Ioc m (m + k)

def SmallCofactor (n : ℕ) : Prop :=
  ∃ a p e : ℕ, a ≤ 8 ∧ p.Prime ∧ 0 < e ∧ a * p ^ e ∈ Ioc n (n + 5)

theorem length_five_small_cofactor {m n : ℕ} (hg : n + 5 ≤ m)
    (h : SmallCofactor n ∨ SmallCofactor m) : lcmInterval m 5 ≠ lcmInterval n 5 := by
  sorry

theorem early_prime_power_upto_1024 {m n k p e : ℕ} (hk : 2 ≤ k) (hK : k ≤ 1024)
    (hg : n + k ≤ m) (hp : p.Prime) (he : 0 < e) (hu : p ^ e ∈ Ioc n (n + k)) :
    lcmInterval m k ≠ lcmInterval n k := by
  sorry

theorem doubled_upto_1024 {m n k u : ℕ} (hk : 2 ≤ k) (hK : k ≤ 1024)
    (hg : n + k ≤ m) (hu : u ∈ Ioc n (n + k)) (hv : 2 * u ∈ Ioc m (m + k)) :
    lcmInterval m k ≠ lcmInterval n k := by
  sorry

theorem collision_restriction {m n k : ℕ} (hk : 0 < k) (hg : n + k ≤ m)
    (h : EarlyPower n k ∨ DoubledPair m n k) (eq : lcmInterval m k = lcmInterval n k) :
    1024 < k ∧ 396738 ≤ m ∧ m < 729 * k := by
  sorry

end Erdos677
