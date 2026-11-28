module

public import PrimePowerFive
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos677

open Finset

private def productFive (n : ℕ) : ℕ :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)

private lemma productFive_pos (n : ℕ) : 0 < productFive n := by
  unfold productFive
  positivity

private lemma dvd_lcmFive (n x : ℕ) (h : n < x ∧ x ≤ n + 5) :
    x ∣ lcmInterval n 5 := by
  exact Finset.dvd_lcm (f := id) (Finset.mem_Ioc.mpr h)

private lemma lcmFive_le_product (n : ℕ) : lcmInterval n 5 ≤ productFive n := by
  apply Nat.le_of_dvd (productFive_pos n)
  apply Finset.lcm_dvd
  intro x hx
  rw [Finset.mem_Ioc] at hx
  have h : x = n + 1 ∨ x = n + 2 ∨ x = n + 3 ∨ x = n + 4 ∨ x = n + 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact (((dvd_mul_right (n + 1) (n + 2)).mul_right _).mul_right _).mul_right _
  · exact (((dvd_mul_left (n + 2) (n + 1)).mul_right _).mul_right _).mul_right _
  · exact ((dvd_mul_left (n + 3) ((n + 1) * (n + 2))).mul_right _).mul_right _
  · exact (dvd_mul_left (n + 4) ((n + 1) * (n + 2) * (n + 3))).mul_right _
  · exact dvd_mul_left (n + 5) ((n + 1) * (n + 2) * (n + 3) * (n + 4))

private lemma productFive_le_lcm (n : ℕ) : productFive n ≤ 24 * lcmInterval n 5 := by
  let L := lcmInterval n 5
  have hL : L ≠ 0 := Finset.lcm_ne_zero_iff.mpr (by
    intro x hx
    have hx' := Finset.mem_Ioc.mp hx
    change x ≠ 0
    omega)
  apply Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hL))
  let q₁ := (n + 2) * (n + 3) * (n + 4) * (n + 5)
  let q₂ := (n + 1) * (n + 3) * (n + 4) * (n + 5)
  let q₃ := (n + 1) * (n + 2) * (n + 4) * (n + 5)
  let q₄ := (n + 1) * (n + 2) * (n + 3) * (n + 5)
  let q₅ := (n + 1) * (n + 2) * (n + 3) * (n + 4)
  have divides {x q : ℕ} (hx : n < x ∧ x ≤ n + 5) (hq : productFive n = x * q) :
      productFive n ∣ L * q := by
    rw [hq]
    exact Nat.mul_dvd_mul_right (dvd_lcmFive n x hx) q
  have d₁ : productFive n ∣ L * q₁ :=
    divides (x := n + 1) (by omega) (by unfold productFive q₁; ring)
  have d₂ : productFive n ∣ L * q₂ :=
    divides (x := n + 2) (by omega) (by unfold productFive q₂; ring)
  have d₃ : productFive n ∣ L * q₃ :=
    divides (x := n + 3) (by omega) (by unfold productFive q₃; ring)
  have d₄ : productFive n ∣ L * q₄ :=
    divides (x := n + 4) (by omega) (by unfold productFive q₄; ring)
  have d₅ : productFive n ∣ L * q₅ :=
    divides (x := n + 5) (by omega) (by unfold productFive q₅; ring)
  let even := 4 * (L * q₂) + 4 * (L * q₄)
  let odd := (L * q₁) + 6 * (L * q₃) + (L * q₅)
  have heven : productFive n ∣ even :=
    dvd_add (dvd_mul_of_dvd_right d₂ _) (dvd_mul_of_dvd_right d₄ _)
  have hodd : productFive n ∣ odd :=
    dvd_add (dvd_add d₁ (dvd_mul_of_dvd_right d₃ _)) d₅
  have iden : odd = 24 * L + even := by
    unfold odd even q₁ q₂ q₃ q₄ q₅
    ring
  rw [iden] at hodd
  simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hodd heven

private lemma lcmFive_ne_of_separated (m n : ℕ) (h : 19 * (n + 5) ≤ 10 * (m + 5)) :
    lcmInterval m 5 ≠ lcmInterval n 5 := by
  have t₁ : 19 * (n + 1) ≤ 10 * (m + 1) := by omega
  have t₂ : 19 * (n + 2) ≤ 10 * (m + 2) := by omega
  have t₃ : 19 * (n + 3) ≤ 10 * (m + 3) := by omega
  have t₄ : 19 * (n + 4) ≤ 10 * (m + 4) := by omega
  have t₅ : 19 * (n + 5) ≤ 10 * (m + 5) := h
  have hprod : 2476099 * productFive n ≤ 100000 * productFive m := by
    calc
      _ = (19 * (n + 1)) * (19 * (n + 2)) * (19 * (n + 3)) *
          (19 * (n + 4)) * (19 * (n + 5)) := by unfold productFive; ring
      _ ≤ (10 * (m + 1)) * (10 * (m + 2)) * (10 * (m + 3)) *
          (10 * (m + 4)) * (10 * (m + 5)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t₁ t₂) t₃) t₄) t₅
      _ = _ := by unfold productFive; ring
  intro heq
  have hleft := lcmFive_le_product n
  have hright := productFive_le_lcm m
  have hpos := productFive_pos n
  rw [heq] at hright
  omega

private lemma prime_pow_dvd_lcm_member {s : Finset ℕ} {p e : ℕ}
    (hp : p.Prime) (he : e > 0) (hs : ∀ x ∈ s, x ≠ 0) (h : p ^ e ∣ s.lcm id) :
    ∃ x ∈ s, p ^ e ∣ x := by
  induction s using Finset.induction_on with
  | empty =>
    have hd : p ^ e ∣ (1 : ℕ) := by simpa using h
    have hle := Nat.le_of_dvd (show 0 < (1 : ℕ) by decide) hd
    have hgt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (Nat.ne_of_gt he)
    omega
  | @insert x s hx ih =>
    have hx' : x ≠ 0 := hs x (Finset.mem_insert_self x s)
    have hs' : ∀ y ∈ s, y ≠ 0 := by
      intro y hy
      exact hs y (Finset.mem_insert_of_mem hy)
    have hL : s.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr hs'
    rw [Finset.lcm_insert] at h
    change p ^ e ∣ Nat.lcm x (s.lcm id) at h
    rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hx' hL),
      Nat.factorization_lcm hx' hL, Finsupp.sup_apply] at h
    rcases le_max_iff.mp h with h | h
    · exact ⟨x, Finset.mem_insert_self x s, (hp.pow_dvd_iff_le_factorization hx').mpr h⟩
    · obtain ⟨y, hy, hd⟩ := ih hs' ((hp.pow_dvd_iff_le_factorization hL).mpr h)
      exact ⟨y, Finset.mem_insert_of_mem hy, hd⟩

private lemma twice_prime_power_le_right_end {m n p e : ℕ}
    (hgap : m ≥ n + 5) (hp : p.Prime) (he : e > 0)
    (hmember : p ^ e ∈ Finset.Ioc n (n + 5))
    (heq : lcmInterval m 5 = lcmInterval n 5) : 2 * (n + 1) ≤ m + 5 := by
  have hd : p ^ e ∣ lcmInterval m 5 := heq ▸ Finset.dvd_lcm (f := id) hmember
  obtain ⟨y, hy, t, ht⟩ :=
    prime_pow_dvd_lcm_member hp he (s := Finset.Ioc m (m + 5)) (by
      intro z hz
      have hz' := Finset.mem_Ioc.mp hz
      omega) hd
  have hy' := Finset.mem_Ioc.mp hy
  have hmember' := Finset.mem_Ioc.mp hmember
  have ht' : 2 ≤ t := by
    by_contra! h
    interval_cases t <;> simp at ht <;> omega
  have hmul := Nat.mul_le_mul_left (p ^ e) ht'
  rw [← ht, Nat.mul_comm (p ^ e) 2] at hmul
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma lcmFive_small :
    ∀ (m : Fin 146) (n : Fin 75), (m : ℕ) ≥ (n : ℕ) + 5 →
      lcmInterval (m : ℕ) 5 ≠ lcmInterval (n : ℕ) 5 := by
  decide

theorem erdos_677_length_five_of_early_prime_power :
    ∀ (m n : ℕ), m ≥ n + 5 →
      (∃ p e : ℕ, p.Prime ∧ e > 0 ∧ p ^ e ∈ Finset.Ioc n (n + 5)) →
        lcmInterval m 5 ≠ lcmInterval n 5 := by
  intro m n hgap ⟨p, e, hp, he, hmember⟩
  by_cases hn : 75 ≤ n
  · intro heq
    have h := twice_prime_power_le_right_end hgap hp he hmember heq
    exact lcmFive_ne_of_separated m n (by omega) heq
  · by_cases hm : 146 ≤ m
    · exact lcmFive_ne_of_separated m n (by omega)
    · exact lcmFive_small ⟨m, by omega⟩ ⟨n, by omega⟩ hgap

end Erdos677
