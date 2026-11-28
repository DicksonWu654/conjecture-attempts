module

public import IntervalLCM.Basic
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos677

open Finset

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

private lemma member_dvd {x n k : ℕ} (hx : x ∈ Ioc n (n+k)) : x ∣ lcmInterval n k :=
  dvd_lcm (f := id) hx

private lemma interval_pos (n k : ℕ) : 0 < lcmInterval n k := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro x hx
  exact (Nat.zero_lt_of_lt (mem_Ioc.mp hx).1).ne'

private lemma interval_dist {n k x y : ℕ} (hx : x ∈ Ioc n (n+k)) (hy : y ∈ Ioc n (n+k)) :
    Nat.dist x y ≤ k - 1 := by
  obtain ⟨_, _⟩ := mem_Ioc.mp hx
  obtain ⟨_, _⟩ := mem_Ioc.mp hy
  unfold Nat.dist
  omega

theorem off_dilation_dvd {m n k t u y : ℕ}
    (hu : u ∈ Ioc n (n+k)) (hv : t*u ∈ Ioc m (m+k))
    (hy : y ∈ Ioc m (m+k)) (hty : ¬ t ∣ y)
    (heq : lcmInterval m k = lcmInterval n k) :
    y ∣ lcmInterval 0 ((t+1)*(k-1)) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p e hp hd
  by_cases he : e = 0
  · simp [he]
  have hL := hd.trans (member_dvd hy)
  rw [heq] at hL
  obtain ⟨x, hx, hdx⟩ := prime_pow_dvd_lcm_member hp (Nat.pos_of_ne_zero he)
    (s := Ioc n (n+k)) (fun z hz ↦ (Nat.zero_lt_of_lt (mem_Ioc.mp hz).1).ne') hL
  have hne : t*x ≠ y := fun h ↦ hty ⟨x, h.symm⟩
  have hpos := Nat.dist_pos_of_ne hne
  have hdist : p^e ∣ Nat.dist (t*x) y := by
    unfold Nat.dist
    have htx : p^e ∣ t*x := dvd_mul_of_dvd_right hdx _
    exact dvd_add (Nat.dvd_sub htx hd) (Nat.dvd_sub hd htx)
  have hbound : Nat.dist (t*x) y ≤ (t+1)*(k-1) := calc
    _ ≤ Nat.dist (t*x) (t*u) + Nat.dist (t*u) y := Nat.dist.triangle_inequality _ _ _
    _ ≤ t*(k-1) + (k-1) := by
      rw [Nat.dist_mul_left]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (interval_dist hx hu)) (interval_dist hv hy)
    _ = _ := by ring
  exact hdist.trans (member_dvd (n := 0) (mem_Ioc.mpr ⟨hpos, by simpa using hbound⟩))

private def apProduct (x d : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => apProduct x d r * (x+d*r)

private lemma ap_first (x d r : ℕ) : apProduct x d (r+1) = x * apProduct (x+d) d r := by
  induction r with
  | zero => simp [apProduct]
  | succ r ih =>
    rw [apProduct, ih]
    change x * apProduct (x+d) d r * (x+d*(r+1)) = x * (apProduct (x+d) d r * (x+d+d*r))
    ring

private lemma ap_div (x d L r : ℕ) (h : ∀ i ≤ r, x+d*i ∣ L) :
    apProduct x d (r+1) ∣ (d^r * r.factorial) * L := by
  induction r generalizing x with
  | zero => simpa [apProduct] using h 0 (by omega)
  | succ r ih =>
    let C := (d^r * r.factorial)*L
    have left : apProduct x d (r+1) ∣ C := ih x (fun i hi ↦ h i (by omega))
    have right : apProduct (x+d) d (r+1) ∣ C := by
      apply ih
      intro i hi
      simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (i+1) (by omega)
    have h₁ : apProduct x d (r+2) ∣ C*(x+d*(r+1)) := Nat.mul_dvd_mul_right left _
    have h₂ : apProduct x d (r+2) ∣ C*x := by
      rw [ap_first, Nat.mul_comm C x]
      exact Nat.mul_dvd_mul_left x right
    have diff := Nat.dvd_sub h₁ h₂
    rw [Nat.mul_add, Nat.add_sub_cancel_left] at diff
    convert diff using 1
    unfold C
    rw [Nat.factorial_succ, pow_succ]
    ring

private lemma ap_lower (x d r : ℕ) : x^r ≤ apProduct x d r := by
  induction r with
  | zero => simp [apProduct]
  | succ r ih =>
    rw [pow_succ, apProduct]
    exact Nat.mul_le_mul ih (by omega)

private lemma carry_of_multiple {n k x q : ℕ} (hq : k < q) (hx : x ∈ Ioc n (n+k))
    (hd : q ∣ x) : q ≤ k % q + n % q := by
  rcases mem_Ioc.mp hx with ⟨h₁,h₂⟩
  have hqpos : 0 < q := by omega
  have hdiv : n / q < x / q := by
    by_contra! hn
    have hh := Nat.mul_le_mul_left q hn
    have hxq := Nat.mul_div_cancel' hd
    have hnn := Nat.mod_add_div n q
    omega
  have hdiv₂ : x/q ≤ (n+k)/q := Nat.div_le_div_right h₂
  rw [Nat.add_div hqpos] at hdiv₂
  simp only [Nat.div_eq_of_lt hq, Nat.add_zero] at hdiv₂
  split at hdiv₂ <;> omega

private lemma interval_dvd_choose (n k : ℕ) (hk : 0 < k) :
    lcmInterval n k ∣ (n+k).choose k * lcmInterval 0 k := by
  apply Finset.lcm_dvd
  intro x hx
  change x ∣ _
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p e hp hd
  let a := p.log k
  have hpka : p^a ≤ k := Nat.pow_le_of_le_log hk.ne' le_rfl
  have haL : p^a ∣ lcmInterval 0 k := member_dvd (mem_Ioc.mpr ⟨pow_pos hp.pos _, by simpa using hpka⟩)
  by_cases hea : e ≤ a
  · exact (pow_dvd_pow p hea).trans (dvd_mul_of_dvd_right haL _)
  have hxpos := Nat.zero_lt_of_lt (mem_Ioc.mp hx).1
  have hlog : e ≤ p.log (n+k) := (Nat.le_log_iff_pow_le hp.one_lt (by omega)).2
    ((Nat.le_of_dvd hxpos hd).trans (mem_Ioc.mp hx).2)
  have hsub : Ioc a e ⊆ {i ∈ Ico 1 (p.log (n+k)+1) | p^i ≤ k % p^i + n % p^i} := by
    intro i hi
    rcases mem_Ioc.mp hi with ⟨hi₁,hi₂⟩
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,
      carry_of_multiple ((Nat.log_lt_iff_lt_pow hp.one_lt hk.ne').1 hi₁) hx
        ((pow_dvd_pow p hi₂).trans hd)⟩
  have hc : p^(e-a) ∣ (n+k).choose k := by
    apply (hp.pow_dvd_iff_le_factorization (Nat.choose_pos (by omega)).ne').2
    rw [Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    simpa using card_le_card hsub
  have hsum : e-a+a = e := by omega
  simpa only [← pow_add, hsum] using Nat.mul_dvd_mul hc haL

private lemma lcm_upto_four (k : ℕ) : lcmInterval 0 k ≤ 4^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 2
    · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> decide
    let a := (k+1)/2
    let b := k/2
    have hab : a+b=k := by dsimp [a,b]; omega
    have hb : 0 < b := by dsimp [b]; omega
    have ha : a < k := by dsimp [a]; omega
    have hba : b ≤ a := by dsimp [a,b]; omega
    have hsmall {x : ℕ} (hx : x ∈ Ioc 0 (0+b)) : x ∣ lcmInterval 0 a :=
      member_dvd (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, by have := (mem_Ioc.mp hx).2; omega⟩)
    have hbdiv : lcmInterval 0 b ∣ lcmInterval 0 a := Finset.lcm_dvd (fun _ hx ↦ hsmall hx)
    have hd : lcmInterval 0 k ∣ k.choose b * lcmInterval 0 a := by
      apply Finset.lcm_dvd
      intro x hx
      have h := mem_Ioc.mp hx
      by_cases hxa : x ≤ a
      · exact dvd_mul_of_dvd_right (member_dvd (n := 0) (mem_Ioc.mpr ⟨h.1, by simpa using hxa⟩)) _
      · have hx' : x ∈ Ioc a (a+b) := mem_Ioc.mpr ⟨by omega, by omega⟩
        have h' := (member_dvd hx').trans (interval_dvd_choose a b hb)
        rw [hab] at h'
        exact h'.trans (Nat.mul_dvd_mul_left _ hbdiv)
    have hchoose : k.choose b ≤ 2^(k-1) := by
      have hr : k-1+1=k := by omega
      simpa only [hr] using Nat.choose_succ_le_two_pow (k-1) b
    calc
      _ ≤ k.choose b * lcmInterval 0 a := Nat.le_of_dvd (Nat.mul_pos (Nat.choose_pos (by omega)) (interval_pos ..)) hd
      _ ≤ 2^(k-1) * 4^a := Nat.mul_le_mul hchoose (ih a ha)
      _ = 2^(k-1+2*a) := by rw [show (4:ℕ)=2^2 by decide, ← pow_mul, pow_add]
      _ ≤ 2^(2*k) := Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega)
      _ = 4^k := by rw [pow_mul]; rfl

private lemma ap_one (n k : ℕ) : apProduct (n+1) 1 k = (n+1).ascFactorial k := by
  induction k with
  | zero => simp [apProduct]
  | succ k ih => rw [apProduct, ih, Nat.ascFactorial_succ]; simp [Nat.mul_comm]

private lemma choose_lower (n k : ℕ) (hk : 0 < k) :
    k * (n+k).choose k ∣ lcmInterval n k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hd := ap_div (n+1) 1 (lcmInterval n (r+1)) r (fun i hi ↦
    member_dvd (mem_Ioc.mpr ⟨by omega, by omega⟩))
  rw [ap_one, Nat.ascFactorial_eq_factorial_mul_choose, Nat.factorial_succ] at hd
  apply (Nat.dvd_of_mul_dvd_mul_left (Nat.factorial_pos r))
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hd

private lemma endpoint_bound {m n k : ℕ} (hk : 0 < k) (heq : lcmInterval m k = lcmInterval n k)
    {a b : ℕ} (hscale : lcmInterval 0 k * b^k ≤ k * a^k) :
    b * (m+1) ≤ a * (n+k) := by
  by_contra! h
  have hm := Nat.le_of_dvd (interval_pos m k) (choose_lower m k hk)
  have hn := Nat.le_of_dvd (Nat.mul_pos (Nat.choose_pos (by omega)) (interval_pos 0 k)) (interval_dvd_choose n k hk)
  rw [heq] at hm
  have hprod : k * apProduct (m+1) 1 k ≤ lcmInterval 0 k * apProduct (n+1) 1 k := by
    rw [ap_one, ap_one, Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose]
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul_left k.factorial (hm.trans hn)
  have upper (j : ℕ) (hj : j ≤ k) : apProduct (n+1) 1 j ≤ (n+k)^j := by
    induction j with
    | zero => simp [apProduct]
    | succ j ih =>
      rw [apProduct, pow_succ]
      exact Nat.mul_le_mul (ih (by omega)) (by omega)
  have h' : k * ((b*(m+1))^k) ≤ k * ((a*(n+k))^k) := calc
    _ = b^k * (k * (m+1)^k) := by rw [Nat.mul_pow]; ring
    _ ≤ b^k * (k * apProduct (m+1) 1 k) := by gcongr; exact ap_lower ..
    _ ≤ b^k * (lcmInterval 0 k * apProduct (n+1) 1 k) := Nat.mul_le_mul_left _ hprod
    _ ≤ (lcmInterval 0 k * b^k) * (n+k)^k := by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul_left (b^k * lcmInterval 0 k) (upper k le_rfl)
    _ ≤ (k*a^k) * (n+k)^k := Nat.mul_le_mul_right _ hscale
    _ = _ := by rw [Nat.mul_pow]; ring
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h hk.ne') hk)) h'

private theorem dilation_product_bound {m n k t u : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hu : u ∈ Ioc n (n+k)) (hv : t*u ∈ Ioc m (m+k))
    (heq : lcmInterval m k = lcmInterval n k) :
    (m+1)^((k-2)/t+1) ≤ (t^((k-2)/t) * ((k-2)/t).factorial) * lcmInterval 0 ((t+1)*(k-1)) := by
  obtain ⟨z, hz₁, hz₂, hz⟩ : ∃ z, m < z ∧ z ≤ m+2 ∧ ¬ t ∣ z := by
    by_cases h : t ∣ m+1
    · refine ⟨m+2, by omega, le_rfl, ?_⟩
      intro h'
      have := Nat.dvd_sub h' h
      simp at this
      omega
    · exact ⟨m+1, by omega, by omega, h⟩
  let j := (k-2)/t
  have htpos : 0 < t := by omega
  have hj := Nat.div_mul_le_self (k-2) t
  have hj₁ : t*j ≤ k-2 := by simpa [j, Nat.mul_comm] using hj
  let D := lcmInterval 0 ((t+1)*(k-1))
  have hzdiv (i : ℕ) (hi : i ≤ j) : z+t*i ∣ D := by
    apply off_dilation_dvd hu hv _ _ heq
    · exact mem_Ioc.mpr ⟨by omega, by have := Nat.mul_le_mul_left t hi; omega⟩
    · simpa [Nat.dvd_add_left (dvd_mul_right t i)] using hz
  have hap := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (pow_pos htpos _) (Nat.factorial_pos _)) (interval_pos ..))
    (ap_div z t D j hzdiv)
  exact (Nat.pow_le_pow_left hz₁ _).trans ((ap_lower ..).trans hap)

theorem dilation_height {m n k t u : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hu : u ∈ Ioc n (n+k)) (hv : t*u ∈ Ioc m (m+k))
    (heq : lcmInterval m k = lcmInterval n k) {B : ℕ}
    (hB : lcmInterval 0 ((t+1)*(k-1)) ≤ B^((t+1)*(k-1))) :
    m < k * B^(t*(t+1)) := by
  let j := (k-2)/t
  have htpos : 0 < t := by omega
  have hj := Nat.div_mul_le_self (k-2) t
  have hrem := Nat.mod_add_div (k-2) t
  have hrem' := Nat.mod_lt (k-2) htpos
  have hj₁ : t*j ≤ k-2 := by simpa [j, Nat.mul_comm] using hj
  have hj₂ : k-1 ≤ t*(j+1) := by dsimp [j]; rw [Nat.mul_succ]; omega
  let D := lcmInterval 0 ((t+1)*(k-1))
  have hap := dilation_product_bound hk ht hu hv heq
  have hjfac : t^j * j.factorial ≤ k^(j+1) := calc
    _ ≤ t^j * j^j := Nat.mul_le_mul_left _ j.factorial_le_pow
    _ = (t*j)^j := (Nat.mul_pow ..).symm
    _ ≤ k^j := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hBpos : 0 < B := by
    by_contra! h
    obtain rfl : B = 0 := by omega
    have hpos : 0 < (t+1)*(k-1) := Nat.mul_pos (by omega) (by omega)
    simp [zero_pow hpos.ne'] at hB
    exact (interval_pos ..).ne' hB
  have hbd : D ≤ (B^(t*(t+1)))^(j+1) := calc
    _ ≤ _ := hB
    _ ≤ B^((t+1)*(t*(j+1))) := Nat.pow_le_pow_right hBpos (Nat.mul_le_mul_left _ hj₂)
    _ = _ := by rw [← pow_mul]; congr 1; ring
  have hfinal : (m+1)^(j+1) ≤ (k * B^(t*(t+1)))^(j+1) := calc
    _ ≤ _ := hap
    _ ≤ _ := Nat.mul_le_mul hjfac hbd
    _ = _ := (Nat.mul_pow ..).symm
  exact lt_of_lt_of_le (Nat.lt_succ_self m) (le_of_not_gt fun h ↦ (Nat.not_le_of_gt (Nat.pow_lt_pow_left h (Nat.succ_ne_zero j))) hfinal)

private lemma multiplier {m n k p e : ℕ} (hg : n+k ≤ m) (hp : p.Prime) (he : 0 < e)
    (hu : p^e ∈ Ioc n (n+k)) (heq : lcmInterval m k = lcmInterval n k) :
    ∃ t, 2 ≤ t ∧ t*p^e ∈ Ioc m (m+k) := by
  have hd := member_dvd hu
  rw [← heq] at hd
  obtain ⟨y,hy,t,ht⟩ := prime_pow_dvd_lcm_member hp he (s := Ioc m (m+k))
    (fun z hz ↦ (Nat.zero_lt_of_lt (mem_Ioc.mp hz).1).ne') hd
  have hu' := mem_Ioc.mp hu
  have hy' := mem_Ioc.mp hy
  rw [Nat.mul_comm] at ht
  refine ⟨t, ?_, ht ▸ hy⟩
  by_contra! h
  rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simp at ht <;> omega

def fastLcm (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => Nat.lcm (n+k+1) (fastLcm n k)

theorem fastLcm_eq (n k : ℕ) : fastLcm n k = lcmInterval n k := by
  induction k with
  | zero => simp [fastLcm, lcmInterval]
  | succ k ih =>
    have hs : Ioc n (n+(k+1)) = insert (n+k+1) (Ioc n (n+k)) := by
      ext x
      simp only [mem_Ioc, mem_insert]
      omega
    rw [fastLcm, ih]
    change _ = (Ioc n (n+(k+1))).lcm id
    rw [hs, Finset.lcm_insert]
    rfl

private lemma later_prime {m n k p : ℕ} (hg : n+k ≤ m) (hp : p.Prime) (hpm : m < p)
    (hpk : p ≤ m+k) : lcmInterval m k ≠ lcmInterval n k := by
  intro eq
  have hd := member_dvd (mem_Ioc.mpr ⟨hpm, hpk⟩)
  rw [eq] at hd
  obtain ⟨x, hx, hd'⟩ := prime_pow_dvd_lcm_member hp (e := 1) (by decide)
    (s := Ioc n (n+k)) (fun z hz ↦ (Nat.zero_lt_of_lt (mem_Ioc.mp hz).1).ne') (by rw [pow_one]; exact hd)
  have hx' := mem_Ioc.mp hx
  have := Nat.le_of_dvd (Nat.zero_lt_of_lt hx'.1) (by simpa using hd' : p ∣ x)
  omega

def row (m k p : ℕ) : Bool :=
  decide (p * (m/p+1) ≤ m+k) &&
  (List.range (m/p+1)).all fun s ↦ (List.range k).all fun i ↦
    let n := p*s-(i+1)
    decide (m < n+k ∨ fastLcm m k ≠ fastLcm n k)

private lemma row_sound {m n k p : ℕ} (hp : p.Prime) (h : row m k p) (hg : n+k ≤ m) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro eq
  obtain ⟨hb,hrow⟩ := Bool.and_eq_true_iff.mp h
  have hbound := of_decide_eq_true hb
  have ht := Nat.mod_lt m hp.pos
  have he := Nat.mod_add_div m p
  have hmem : p*(m/p+1) ∈ Ioc m (m+k) := by
    apply mem_Ioc.mpr
    exact ⟨by rw [Nat.mul_succ]; omega, hbound⟩
  have hd := (dvd_mul_right p (m/p+1)).trans (member_dvd hmem)
  rw [eq] at hd
  obtain ⟨x,hx,hdx⟩ := prime_pow_dvd_lcm_member hp (e := 1) (by decide)
    (s := Ioc n (n+k)) (fun z hz ↦ (Nat.zero_lt_of_lt (mem_Ioc.mp hz).1).ne') (by rw [pow_one]; exact hd)
  obtain ⟨s,hs⟩ : p ∣ x := by simpa using hdx
  rcases mem_Ioc.mp hx with ⟨hx₁,hx₂⟩
  have hs' : s ≤ m/p := (Nat.le_div_iff_mul_le hp.pos).2 (by rw [Nat.mul_comm, ← hs]; omega)
  have H := List.all_eq_true.mp (List.all_eq_true.mp hrow s (List.mem_range.mpr (by omega)))
    (x-n-1) (List.mem_range.mpr (by omega))
  have heval := of_decide_eq_true H
  have hid : p*s-(x-n-1+1)=n := by omega
  simp only [hid, fastLcm_eq] at heval
  exact heval.elim (Nat.not_lt_of_ge hg) (fun hne ↦ hne eq)

def trialPrime (p : ℕ) : Bool :=
  let t := 2^(p.log2/2+1)
  decide (2 ≤ p ∧ p < t*t) && (List.range (t-2)).all (fun i ↦ decide (p % (i+2) ≠ 0))

private lemma trialPrime_sound {p : ℕ} (h : trialPrime p) : p.Prime := by
  let t := 2^(p.log2/2+1)
  obtain ⟨hp,hdiv⟩ := Bool.and_eq_true_iff.mp h
  have bounds : 2 ≤ p ∧ p < t*t := of_decide_eq_true hp
  refine Nat.prime_def_le_sqrt.mpr ⟨bounds.1, ?_⟩
  intro m hm hs hd
  have hsq := Nat.le_sqrt.mp hs
  have hlt : m < t := by
    by_contra! hle
    have := Nat.mul_le_mul hle hle
    omega
  have hmod := of_decide_eq_true (List.all_eq_true.mp hdiv (m-2) (List.mem_range.mpr (show m-2 < t-2 by omega)))
  rw [show m-2+2=m by omega, Nat.mod_eq_zero_of_dvd hd] at hmod
  exact hmod rfl

def cover (k : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, p::ps => trialPrime p &&
    (if a < p then decide (p ≤ a+k) && cover k p ps else row a k p && cover k (a+1) ps)

def coverEnd : ℕ → List ℕ → ℕ
  | a, [] => a
  | a, p::ps => coverEnd (max (a+1) p) ps

theorem cover_sound {k m n : ℕ} (hg : n+k ≤ m) (ps : List ℕ) (a : ℕ)
    (hlo : a ≤ m) (hhi : m < coverEnd a ps) (h : cover k a ps) :
    lcmInterval m k ≠ lcmInterval n k := by
  induction ps generalizing a with
  | nil => simp [coverEnd] at hhi; omega
  | cons p ps ih =>
    simp only [cover, Bool.and_eq_true] at h
    obtain ⟨hpp,h⟩ := h
    have hp := trialPrime_sound hpp
    rw [coverEnd] at hhi
    by_cases hap : a < p
    · simp only [ite_eq_left hap, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [max_eq_right (by omega)] at hhi
      by_cases hmp : m < p
      · exact later_prime hg hp hmp (by omega)
      · exact ih p (by omega) hhi h.2
    · simp only [ite_eq_right hap, Bool.and_eq_true] at h
      rw [max_eq_left (by omega)] at hhi
      by_cases ham : a=m
      · exact ham ▸ row_sound hp h.1 (by omega)
      · exact ih (a+1) (by omega) hhi h.2

def primeChain (k : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, p::ps => (decide (a < p ∧ p ≤ a+k) && trialPrime p) && primeChain k p ps

theorem primeChain_sound {k m n w : ℕ} (hw : w ≤ k) (hg : n+k ≤ m) (ps : List ℕ) (a : ℕ)
    (hlo : a ≤ m) (hhi : m < coverEnd a ps) (h : primeChain w a ps) :
    lcmInterval m k ≠ lcmInterval n k := by
  induction ps generalizing a with
  | nil => simp [coverEnd] at hhi; omega
  | cons p ps ih =>
    simp only [primeChain, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [coverEnd, max_eq_right (by omega)] at hhi
    by_cases hm : m < p
    · exact later_prime hg (trialPrime_sound h.1.2) hm (by omega)
    · exact ih p (by omega) hhi h.2

theorem height_at_scale {m n k p e H : ℕ} (hk : 2 ≤ k) (hg : n+k ≤ m)
    (hp : p.Prime) (he : 0 < e) (hu : p^e ∈ Ioc n (n+k)) (eq : lcmInterval m k = lcmInterval n k)
    (hr : fastLcm 0 k * 10^k ≤ k * 29^k)
    (hsmall : 116*k ≤ H)
    (hprod : 2^((k-2)/2) * ((k-2)/2).factorial * fastLcm 0 (3*(k-1)) < (H+1)^((k-2)/2+1)) :
    m < H := by
  obtain ⟨t, ht, hv⟩ := multiplier hg hp he hu eq
  by_cases ht' : t=2
  · subst t
    have hb := dilation_product_bound hk ht hu hv eq
    rw [fastLcm_eq] at hprod
    by_contra! hm
    have hh := Nat.pow_le_pow_left (Nat.succ_le_succ hm) ((k-2)/2+1)
    exact (Nat.not_lt_of_ge (hh.trans hb)) hprod
  · rw [fastLcm_eq] at hr
    have hb := endpoint_bound (by omega) eq hr
    have h₁ := mem_Ioc.mp hu
    have h₂ := mem_Ioc.mp hv
    have := Nat.mul_le_mul_right (p^e) (show 3 ≤ t by omega)
    omega

theorem fourBound (k : ℕ) : lcmInterval 0 k ≤ 4^k := lcm_upto_four k

theorem doubled_numeric {m n k u H : ℕ} (hk : 2 ≤ k) (hu : u ∈ Ioc n (n+k))
    (hv : 2*u ∈ Ioc m (m+k)) (heq : lcmInterval m k = lcmInterval n k)
    (hprod : 2^((k-2)/2)*((k-2)/2).factorial*fastLcm 0 (3*(k-1)) < (H+1)^((k-2)/2+1)) : m < H := by
  have hb := dilation_product_bound hk (by decide) hu hv heq
  rw [fastLcm_eq] at hprod
  by_contra! hm
  exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_left (Nat.succ_le_succ hm) _).trans hb)) hprod

theorem prime_in_later_excludes {m n k p : ℕ} (hg : n+k ≤ m) (hp : p.Prime) (hm : m < p) (he : p ≤ m+k) :
    lcmInterval m k ≠ lcmInterval n k := later_prime hg hp hm he

theorem height_with_scale {m n k p e : ℕ} (hk : 2 ≤ k) (hg : n+k ≤ m) (hp : p.Prime) (he : 0 < e)
    (hu : p^e ∈ Ioc n (n+k)) (eq : lcmInterval m k = lcmInterval n k)
    (hs : lcmInterval 0 k * 100^k ≤ 298^k) (hthree : lcmInterval 0 (3*(k-1)) ≤ 3^(3*(k-1))) : m < 729*k := by
  obtain ⟨t,ht,hv⟩ := multiplier hg hp he hu eq
  by_cases ht' : t=2
  · subst t
    simpa [Nat.mul_comm] using dilation_height hk ht hu hv eq hthree
  · have h := endpoint_bound (by omega) eq (hs.trans (Nat.le_mul_of_pos_left _ (by omega)))
    have h₁ := mem_Ioc.mp hu
    have h₂ := mem_Ioc.mp hv
    have := Nat.mul_le_mul_right (p^e) (show 3 ≤ t by omega)
    omega

theorem scale_band {a k b : ℕ} (hak : a ≤ k) (hkb : k ≤ b)
    (h : fastLcm 0 b * 100^a ≤ 298^a) : lcmInterval 0 k * 100^k ≤ 298^k := by
  have hd : lcmInterval 0 k ∣ lcmInterval 0 b := by
    apply Finset.lcm_dvd
    intro i hi
    change i ∣ lcmInterval 0 b
    have hi' := mem_Ioc.mp hi
    exact member_dvd (mem_Ioc.mpr ⟨hi'.1, by omega⟩)
  have hl := Nat.le_of_dvd (interval_pos 0 b) hd
  rw [fastLcm_eq] at h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hak
  rw [pow_add, pow_add, ← Nat.mul_assoc]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_right _ hl).trans h) (Nat.pow_le_pow_left (by decide) j)

theorem five_defect (n : ℕ) : ∃ d : ℕ, d ∣ 24 ∧
    (n+1)*(n+2)*(n+3)*(n+4)*(n+5) = lcmInterval n 5 * d := by
  let C := (n+5).choose 5
  have P : (n+1)*(n+2)*(n+3)*(n+4)*(n+5) = 120*C := by
    have h := Nat.ascFactorial_eq_factorial_mul_choose n 5
    simp [Nat.ascFactorial_succ, Nat.factorial_succ, C] at h ⊢
    nlinarith
  have hL := interval_dvd_choose n 5 (by decide)
  have hbase : lcmInterval (0:ℕ) 5 = 60 := by decide
  rw [hbase] at hL
  have hd : lcmInterval n 5 ∣ 120*C := hL.trans ⟨2, by dsimp [C]; ring⟩
  obtain ⟨d,hd⟩ := hd
  refine ⟨d, ?_, P.trans hd⟩
  have hv := choose_lower n 5 (by decide)
  obtain ⟨v,hv⟩ := hv
  apply Nat.dvd_of_mul_dvd_mul_left (interval_pos n 5)
  rw [← hd, hv]
  exact ⟨v, by dsimp [C]; ring⟩

theorem five_endpoint {m n : ℕ} (eq : lcmInterval m 5 = lcmInterval n 5) :
    10*(m+1) ≤ 17*(n+5) := endpoint_bound (by decide) eq (by decide)

theorem supported_multiple {n m k a p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hu : a*p^e ∈ Ioc n (n+k)) (eq : lcmInterval m k = lcmInterval n k) :
    ∃ b, b*p^e ∈ Ioc m (m+k) := by
  have hd := (dvd_mul_left (p^e) a).trans (member_dvd hu)
  rw [← eq] at hd
  obtain ⟨y,hy,b,hyb⟩ := prime_pow_dvd_lcm_member hp he (s := Ioc m (m+k))
    (fun z hz ↦ (Nat.zero_lt_of_lt (mem_Ioc.mp hz).1).ne') hd
  exact ⟨b, (show b*p^e=y by rw [hyb, Nat.mul_comm]) ▸ hy⟩

end Erdos677
