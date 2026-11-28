module

public import IntervalLCM.Dilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Erdos677

open Finset

private def five (n : ℕ) := (n+1)*(n+2)*(n+3)*(n+4)*(n+5)

private lemma scaled_window {n c q : ℕ} (hq : 600 ≤ q) (hc : c*q ∈ Ioc n (n+5)) :
    q^5*(c*600-4)^5 ≤ 600^5*five n ∧ 600^5*five n ≤ q^5*(c*600+4)^5 := by
  obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hc
  have lo : q*(c*600-4) ≤ 600*(n+1) := by
    rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
    nlinarith
  have hi : 600*(n+5) ≤ q*(c*600+4) := by nlinarith
  have lp : (n+1)^5 ≤ five n := by
    unfold five
    simp only [pow_succ, pow_zero, Nat.one_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)) (by omega)) (by omega)
  have up : five n ≤ (n+5)^5 := by
    unfold five
    simp only [pow_succ, pow_zero, Nat.one_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)) le_rfl
  constructor
  · have h := Nat.pow_le_pow_left lo 5
    rw [Nat.mul_pow, Nat.mul_pow] at h
    exact h.trans (Nat.mul_le_mul_left _ lp)
  · have h := Nat.pow_le_pow_left hi 5
    rw [Nat.mul_pow, Nat.mul_pow] at h
    exact (Nat.mul_le_mul_left _ up).trans h

private def fits (a b d f : ℕ) : Prop :=
  d*(b*600-4)^5 ≤ f*(a*600+4)^5 ∧ f*(a*600-4)^5 ≤ d*(b*600+4)^5

private instance (a b d f : ℕ) : Decidable (fits a b d f) := by unfold fits; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma chart : ∀ a : Fin 9, ∀ b : Fin 17, (a : ℕ) < b → ∀ d : Fin 25, d.val ∣ 24 →
    ∀ f : Fin 25, f.val ∣ 24 → ¬ fits a b d f := by decide

private lemma coefficient_compare {u v d f L q z w : ℕ} (hq : 0 < q)
    (h₁ : q^5*u ≤ 600^5*z) (h₂ : 600^5*w ≤ q^5*v) (hm : z = L*f) (hn : w = L*d) :
    d*u ≤ f*v := by
  have h₃ : q^5*(d*u) ≤ q^5*(f*v) := calc
    _ = d*(q^5*u) := by ring
    _ ≤ d*(600^5*z) := Nat.mul_le_mul_left _ h₁
    _ = f*(600^5*w) := by rw [hm, hn]; ring
    _ ≤ f*(q^5*v) := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h₃ (pow_pos hq _)

theorem five_small_cofactor_large {m n a p e : ℕ} (hm : 8200 ≤ m)
    (hg : n+5 ≤ m) (ha : a ≤ 8) (hp : p.Prime) (he : 0 < e)
    (hx : a*p^e ∈ Ioc n (n+5)) : lcmInterval m 5 ≠ lcmInterval n 5 := by
  intro eq
  let q := p^e
  have hqpos : 0 < q := pow_pos hp.pos _
  have hxa : a*q ∈ Ioc n (n+5) := hx
  obtain ⟨b,hy⟩ := supported_multiple hp he hx eq
  have hyb : b*q ∈ Ioc m (m+5) := hy
  have h₁ := mem_Ioc.mp hxa
  have h₂ := mem_Ioc.mp hyb
  have hend := five_endpoint eq
  have ha' := Nat.mul_le_mul_right q ha
  have hQ : 600 ≤ q := by omega
  have hab : a < b := by
    by_contra! hba
    have := Nat.mul_le_mul_right q hba
    omega
  have hb : b ≤ 16 := by
    by_contra! hb
    have := Nat.mul_le_mul_right q (show 17 ≤ b by omega)
    omega
  obtain ⟨d,hd,hdn⟩ := five_defect n
  obtain ⟨f,hf,hfm⟩ := five_defect m
  change five n = _ at hdn
  change five m = _ at hfm
  rw [eq] at hfm
  obtain ⟨l₁,r₁⟩ := scaled_window hQ hxa
  obtain ⟨l₂,r₂⟩ := scaled_window hQ hyb
  exact chart ⟨a,by omega⟩ ⟨b,by omega⟩ hab
    ⟨d,by have := Nat.le_of_dvd (by decide : 0 < 24) hd; omega⟩ hd
    ⟨f,by have := Nat.le_of_dvd (by decide : 0 < 24) hf; omega⟩ hf
    ⟨coefficient_compare hqpos l₂ r₁ hfm hdn, coefficient_compare hqpos l₁ r₂ hdn hfm⟩

end Erdos677
