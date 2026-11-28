module

public import IntervalLCM

@[expose] public section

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
  by_cases hm : m < 8200
  · exact five_core hg hm
  intro eq
  have early : SmallCofactor n := by
    rcases h with h | ⟨a,p,e,ha,hp,he,hy⟩
    · exact h
    · obtain ⟨b, hx⟩ := supported_multiple hp he hy eq.symm
      have h₁ := mem_Ioc.mp hx
      have h₂ := mem_Ioc.mp hy
      have hb : b < a := by
        by_contra! hn
        have := Nat.mul_le_mul_right (p^e) hn
        omega
      exact ⟨b,p,e,by omega,hp,he,hx⟩
  obtain ⟨a,p,e,ha,hp,he,hx⟩ := early
  exact five_small_cofactor_large (by omega) hg ha hp he hx eq

private lemma scale_all (k : ℕ) : lcmInterval 0 k * 100^k ≤ 298^k := by
  by_cases hk : k < 7224
  · exact scale_small hk
  · exact scale_large k (by omega)

private lemma three_all (k : ℕ) : lcmInterval 0 k ≤ 3^k := by
  have h := (scale_all k).trans (Nat.pow_le_pow_left (by decide : 298 ≤ 3*100) k)
  rw [Nat.mul_pow] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

private lemma length_one {m n : ℕ} (hg : n+1 ≤ m) : lcmInterval m 1 ≠ lcmInterval n 1 := by
  rw [← fastLcm_eq, ← fastLcm_eq]
  simpa [fastLcm] using (show m+1 ≠ n+1 by omega)

theorem early_prime_power_upto_1024 {m n k p e : ℕ} (hk : 2 ≤ k) (hK : k ≤ 1024)
    (hg : n + k ≤ m) (hp : p.Prime) (he : 0 < e) (hu : p ^ e ∈ Ioc n (n + k)) :
    lcmInterval m k ≠ lcmInterval n k :=
  early_prime_power_core hk hK hg hp he hu

theorem doubled_upto_1024 {m n k u : ℕ} (hk : 2 ≤ k) (hK : k ≤ 1024)
    (hg : n + k ≤ m) (hu : u ∈ Ioc n (n + k)) (hv : 2 * u ∈ Ioc m (m + k)) :
    lcmInterval m k ≠ lcmInterval n k :=
  doubled_core hk hK hg hu hv

theorem collision_restriction {m n k : ℕ} (hk : 0 < k) (hg : n + k ≤ m)
    (h : EarlyPower n k ∨ DoubledPair m n k) (eq : lcmInterval m k = lcmInterval n k) :
    1024 < k ∧ 396738 ≤ m ∧ m < 729 * k := by
  have hk₂ : 2 ≤ k := by
    by_contra! hsmall
    obtain rfl : k=1 := by omega
    exact length_one hg eq
  have hlarge : 1024 < k := by
    by_contra! hK
    rcases h with ⟨p,e,hp,he,hu⟩ | ⟨u,hu,hv⟩
    · exact early_prime_power_upto_1024 hk₂ hK hg hp he hu eq
    · exact doubled_upto_1024 hk₂ hK hg hu hv eq
  refine ⟨hlarge, ?_, ?_⟩
  · by_contra! hm
    exact large_length_finite_core hlarge hm hg eq
  · rcases h with ⟨p,e,hp,he,hu⟩ | ⟨u,hu,hv⟩
    · exact height_with_scale hk₂ hg hp he hu eq (scale_all k) (three_all _)
    · simpa [Nat.mul_comm] using dilation_height hk₂ (by decide) hu hv eq (three_all _)

theorem prime_power_or_doubled_exclusion {m n k : ℕ} (hk : 0 < k) (hg : n+k ≤ m)
    (h : EarlyPower n k ∨ DoubledPair m n k)
    (range : k ≤ 1024 ∨ m < 396738 ∨ 729*k ≤ m) : lcmInterval m k ≠ lcmInterval n k := by
  intro eq
  have := collision_restriction hk hg h eq
  omega

def ShortPrimeInterval : Prop :=
  ∀ m k : ℕ, 396738 ≤ m → m < 729*k → ∃ p : ℕ, p.Prime ∧ m < p ∧ p ≤ m+k

theorem all_lengths_of_short_prime_interval (primes : ShortPrimeInterval)
    {m n k : ℕ} (hk : 0 < k) (hg : n+k ≤ m) (h : EarlyPower n k ∨ DoubledPair m n k) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro eq
  obtain ⟨_,hm,hr⟩ := collision_restriction hk hg h eq
  obtain ⟨p,hp,hl,hu⟩ := primes m k hm hr
  exact prime_in_later_excludes hg hp hl hu eq

def VerifiedCase (m n k : ℕ) : Prop :=
  k = 1 ∨ (k = 5 ∧ (SmallCofactor n ∨ SmallCofactor m)) ∨
    ((EarlyPower n k ∨ DoubledPair m n k) ∧ (k ≤ 1024 ∨ m < 396738 ∨ 729*k ≤ m))

theorem verified_cases {m n k : ℕ} (hk : 0 < k) (hg : n+k ≤ m) (h : VerifiedCase m n k) :
    lcmInterval m k ≠ lcmInterval n k := by
  rcases h with rfl | ⟨rfl, h⟩ | ⟨h, hr⟩
  · exact length_one hg
  · exact length_five_small_cofactor hg h
  · exact prime_power_or_doubled_exclusion hk hg h hr

namespace Reduction

variable (remaining : ∀ m n k : ℕ, k > 0 → m ≥ n+k → ¬ VerifiedCase m n k →
  lcmInterval m k ≠ lcmInterval n k)

include remaining in
theorem erdos_677 :
    ∀ (m n k : ℕ), k > 0 → m ≥ n + k → lcmInterval m k ≠ lcmInterval n k := by
  intro m n k hk hg
  by_cases hc : VerifiedCase m n k
  · exact verified_cases hk hg hc
  · exact remaining m n k hk hg hc

end Reduction

end Erdos677
