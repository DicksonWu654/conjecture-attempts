/-
Copyright 2026 The Formal Conjectures Authors.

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

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

namespace DecimalBlocks

open Finset

def binaryDigits (m : ℕ) : Prop :=
  ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1

def value (l : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range l, f i * 10 ^ i

def subsetResidues (n : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | l + 1 => subsetResidues n l ∪ (subsetResidues n l).image (fun r => (r + 10 ^ l) % n)

end DecimalBlocks

namespace OeisA4290

open DecimalBlocks

noncomputable def a (n : ℕ) : ℕ :=
  sInf { m : ℕ | 0 < m ∧ n ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 }

theorem benchmark_closed_form (k : ℕ) : a (10 ^ k - 1) = (10 ^ (9 * k) - 1) / 9 := by
  sorry

theorem least_multiple_mem {n : ℕ} (hn : 0 < n) :
    0 < a n ∧ n ∣ a n ∧ binaryDigits (a n) := by
  sorry

theorem record_iff {k n : ℕ} (hn : 0 < n) :
    a n < a (10 ^ k - 1) ↔
      ∃ f : ℕ → ℕ, (∀ i < 9 * k, f i ≤ 1) ∧ (∃ i < 9 * k, 0 < f i) ∧
        (∃ i < 9 * k, f i = 0) ∧ n ∣ value (9 * k) f := by
  sorry

theorem record_zero (k : ℕ) (hk : 0 < k) : a 0 < a (10 ^ k - 1) := by
  sorry

theorem record_at_exponent_zero : ∀ n < 10 ^ 0 - 1, a n < a (10 ^ 0 - 1) := by
  sorry

theorem record_at_one : ∀ n < 10 ^ 1 - 1, a n < a (10 ^ 1 - 1) := by
  sorry

theorem record_at_two : ∀ n < 10 ^ 2 - 1, a n < a (10 ^ 2 - 1) := by
  sorry

theorem record_for_linear_range {n k : ℕ} (hn : n ≤ 9 * k) (hr : n < 10 ^ k - 1) :
    a n < a (10 ^ k - 1) := by
  sorry

theorem record_for_divisor {n k : ℕ} (hlt : n < 10 ^ k - 1) (hd : n ∣ 10 ^ k - 1) :
    a n < a (10 ^ k - 1) := by
  sorry

theorem record_of_base_divisor {t k n : ℕ} (ht : 0 < t) (htk : t ≤ k)
    (h : n ∣ 10 ^ t - 1) (hn : n < 10 ^ k - 1) : a n < a (10 ^ k - 1) := by
  sorry

theorem record_of_plus_divisor {n k t : ℕ} (hk : 0 < k) (ht : t < 9 * k)
    (h : n ∣ 10 ^ t + 1) : a n < a (10 ^ k - 1) := by
  sorry

theorem record_of_reachable {n k t : ℕ} (hn : 0 < n) (ht : t + 1 < 9 * k)
    (h : (n - 10 ^ t % n) % n ∈ subsetResidues n t) : a n < a (10 ^ k - 1) := by
  sorry

theorem record_of_double {n k t : ℕ} (hn : 0 < n) (ht : 0 < t) (hsize : n < 10 ^ t)
    (hlen : 4 * t < 9 * k) (h : 10 ^ t ≡ 2 [MOD n]) : a n < a (10 ^ k - 1) := by
  sorry

theorem prime_power_no_tie_in_range {p e k : ℕ} (hp : p.Prime) (hr : p ^ e < 10 ^ k - 1) :
    a (p ^ e) ≠ a (10 ^ k - 1) := by
  sorry

theorem record_for_prime_power_divisor {p e k : ℕ} (hp : p.Prime)
    (hr : p ^ e < 10 ^ k - 1) (hd : p ^ e ∣ a (10 ^ k - 1)) :
    a (p ^ e) < a (10 ^ k - 1) := by
  sorry

end OeisA4290
