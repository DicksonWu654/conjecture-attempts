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

theorem erdos_677_length_five_of_early_prime_power :
    ∀ (m n : ℕ), m ≥ n + 5 →
      (∃ p e : ℕ, p.Prime ∧ e > 0 ∧ p ^ e ∈ Finset.Ioc n (n + 5)) →
        lcmInterval m 5 ≠ lcmInterval n 5 := by
  sorry

end Erdos677
