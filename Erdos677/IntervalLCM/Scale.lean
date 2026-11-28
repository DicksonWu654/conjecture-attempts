module

public import IntervalLCM.Dilation
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

public section

namespace Erdos677

open Finset
set_option exponentiation.threshold 10000

private lemma weighted (a b c d r : ℕ) : ∃ M : ℕ,
    a.factorial*b.factorial*c.factorial*d.factorial*r.factorial*M = (a+b+c+d+r).factorial ∧
    M ≤ 2^a*3^b*7^c*43^d*1806^r := by
  let f : Fin 5 → ℕ := ![a,b,c,d,r]
  let w : Fin 5 → ℕ := ![903,602,258,42,1]
  let M := Nat.multinomial univ f
  have hf : ∑ i, f i = a+b+c+d+r := by simp [f, Fin.sum_univ_succ]; omega
  have hw : ∑ i, w i = 1806 := by decide
  refine ⟨M, ?_, ?_⟩
  · have h := Nat.multinomial_spec univ f
    rw [hf] at h
    simpa [M, f, Fin.prod_univ_succ, Nat.mul_assoc] using h
  · have hmem : f ∈ piAntidiag univ (a+b+c+d+r) := mem_piAntidiag.mpr ⟨hf, by simp⟩
    have h := Finset.single_le_sum (f := fun g : Fin 5 → ℕ ↦ Nat.multinomial univ g * ∏ i, w i ^ g i)
      (fun _ _ ↦ Nat.zero_le _) hmem
    have hexp := Finset.sum_pow_eq_sum_piAntidiag univ w (a+b+c+d+r)
    simp only [Nat.cast_id,hw] at hexp
    rw [← hexp] at h
    let W := 903^a*602^b*258^c*42^d
    let A := 2^a*3^b*7^c*43^d*1806^r
    have hL : M*W ≤ 1806^(a+b+c+d+r) := by
      simpa [M, W, w, f, Fin.prod_univ_succ, Nat.mul_assoc] using h
    have hR : A*W = 1806^(a+b+c+d+r) := by
      unfold A W
      simp only [pow_add]
      calc
        _ = (2^a*903^a)*(3^b*602^b)*(7^c*258^c)*(43^d*42^d)*1806^r := by ring
        _ = _ := by simp only [← Nat.mul_pow]
    rw [← hR] at hL
    exact Nat.le_of_mul_le_mul_right hL (by dsimp [W]; positivity)

private lemma total_div_le (a b c d r q : ℕ) :
    a/q+b/q+c/q+d/q+r/q ≤ (a+b+c+d+r)/q := by
  have h₁ := Nat.div_add_div_le_add_div (x := a) (y := b) (z := q)
  have h₂ := Nat.div_add_div_le_add_div (x := a+b) (y := c) (z := q)
  have h₃ := Nat.div_add_div_le_add_div (x := a+b+c) (y := d) (z := q)
  have h₄ := Nat.div_add_div_le_add_div (x := a+b+c+d) (y := r) (z := q)
  omega

private lemma commute_div (n d q : ℕ) : n/d/q = n/q/d := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul]

private lemma lcm_split {n r M : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hs : n/2+n/3+n/7+n/43+r = n)
    (hspec : (n/2).factorial*(n/3).factorial*(n/7).factorial*(n/43).factorial*r.factorial*M = n.factorial) :
    lcmInterval 0 n ∣ M * lcmInterval 0 r := by
  have hM : M ≠ 0 := by intro h; simp [h, (Nat.factorial_pos n).ne'.symm] at hspec
  apply Finset.lcm_dvd
  intro x hx
  change x ∣ _
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p e hp hd
  have hx' := mem_Ioc.mp hx
  have hxpos : 0 < x := by omega
  have hpn : p^e ≤ n := by have := Nat.le_of_dvd hxpos hd; omega
  let u := p.log r
  have hsmall : p^u ∣ lcmInterval 0 r := Finset.dvd_lcm (f := id)
    (mem_Ioc.mpr ⟨pow_pos hp.pos _, by simpa using Nat.pow_le_of_le_log hr.ne' (le_refl (p.log r))⟩)
  by_cases heu : e ≤ u
  · exact (pow_dvd_pow p heu).trans (dvd_mul_of_dvd_right hsmall _)
  let B := p.log n + 1
  let S := Ico 1 B
  have hlog (a : ℕ) (ha : a ≤ n) : p.log a < B := (Nat.log_mono_right ha).trans_lt (Nat.lt_succ_self _)
  have hval (a : ℕ) (ha : a ≤ n) : a.factorial.factorization p = ∑ i ∈ S, a/p^i :=
    Nat.factorization_factorial hp (hlog a ha)
  have hcount :
      ∑ i ∈ S, ((n/2)/p^i+(n/3)/p^i+(n/7)/p^i+(n/43)/p^i+r/p^i + (if i ∈ Ioc u e then 1 else 0))
        ≤ ∑ i ∈ S, n/p^i := by
    apply sum_le_sum
    intro i _
    split_ifs with hi
    · obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
      have hlt : r < p^i := (Nat.log_lt_iff_lt_pow hp.one_lt hr.ne').1 hlo
      have hq : p^i ≤ n := (Nat.pow_le_pow_right hp.pos hhi).trans hpn
      have hpos : 0 < n/p^i := Nat.div_pos hq (pow_pos hp.pos _)
      rw [Nat.div_eq_of_lt hlt, Nat.add_zero]
      rw [commute_div n 2, commute_div n 3, commute_div n 7, commute_div n 43]
      omega
    · simpa [hs] using total_div_le (n/2) (n/3) (n/7) (n/43) r (p^i)
  have sub : Ioc u e ⊆ S := by
    intro i hi
    have hi' := mem_Ioc.mp hi
    have hle := (Nat.le_log_iff_pow_le hp.one_lt hn.ne').2 hpn
    exact mem_Ico.mpr ⟨by omega, by dsimp [B]; omega⟩
  have hcard : (∑ i ∈ S, if i ∈ Ioc u e then 1 else 0) = e-u := by
    rw [Finset.sum_boole, show S.filter (· ∈ Ioc u e) = Ioc u e by ext i; simp only [mem_filter]; exact and_iff_right_of_imp (fun h ↦ sub h)]
    simp
  simp only [Finset.sum_add_distrib, hcard] at hcount
  rw [← hval (n/2) (by omega), ← hval (n/3) (by omega), ← hval (n/7) (by omega),
    ← hval (n/43) (by omega), ← hval r (by omega), ← hval n le_rfl] at hcount
  have hsum := congrArg (fun z : ℕ ↦ z.factorization p) hspec
  simp (disch := first | assumption | positivity) only [Nat.factorization_mul, Finsupp.add_apply] at hsum
  have hlarge : p^(e-u) ∣ M := (hp.pow_dvd_iff_le_factorization hM).2 (by omega)
  simpa only [← pow_add, show e-u+u=e by omega] using Nat.mul_dvd_mul hlarge hsmall

theorem scale_large (n : ℕ) (hn : 7224 ≤ n) :
    lcmInterval 0 n * 100^n ≤ 298^n := by
  let a := n/2
  let b := n/3
  let c := n/7
  let d := n/43
  let r := n-(a+b+c+d)
  have hs : a+b+c+d+r = n := by dsimp [r,a,b,c,d]; omega
  have hr : 0 < r := by dsimp [r,a,b,c,d]; omega
  have hround : 1806*r ≤ 2*n := by dsimp [r,a,b,c,d]; omega
  obtain ⟨M,hm,hw⟩ := weighted a b c d r
  rw [hs] at hm
  have hmpos : 0 < M := by
    apply Nat.pos_of_ne_zero
    intro h
    simp [h, (Nat.factorial_pos n).ne'.symm] at hm
  have hd := lcm_split (by omega) hr hs hm
  have hlpos : 0 < lcmInterval 0 r := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr
    (fun x hx ↦ (mem_Ioc.mp hx).1.ne'))
  have hupper : lcmInterval 0 n ≤ 2^a*3^b*7^c*43^d*7224^r := calc
    _ ≤ M*lcmInterval 0 r := Nat.le_of_dvd (Nat.mul_pos hmpos hlpos) hd
    _ ≤ _ := Nat.mul_le_mul hw (fourBound r)
    _ = _ := by rw [Nat.mul_assoc, ← Nat.mul_pow]
  let A : ℕ := 2^903*3^602*7^258*43^42*7224^2
  have bound (x h s : ℕ) (hx : 0 < x) (hhs : h*1806 ≤ s*n) :
      (x^h)^1806 ≤ (x^s)^n := by
    rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right hx hhs
  have hl : (lcmInterval 0 n)^1806 ≤ A^n := calc
    _ ≤ _ := Nat.pow_le_pow_left hupper 1806
    _ ≤ _ := by
      unfold A
      simp only [Nat.mul_pow]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (bound 2 a 903 (by decide) (by dsimp [a]; omega)) (bound 3 b 602 (by decide) (by dsimp [b]; omega)))
        (bound 7 c 258 (by decide) (by dsimp [c]; omega))) (bound 43 d 42 (by decide) (by dsimp [d]; omega)))
        (bound 7224 r 2 (by decide) (by omega))
  have hnumeral : A * 100^1806 ≤ 298^1806 := by decide
  have hpow : (lcmInterval 0 n * 100^n)^1806 ≤ (298^n)^1806 := calc
    _ = (lcmInterval 0 n)^1806 * (100^1806)^n := by rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm n, pow_mul]
    _ ≤ A^n * (100^1806)^n := Nat.mul_le_mul_right _ hl
    _ ≤ _ := by rw [← Nat.mul_pow, ← pow_mul, Nat.mul_comm n, pow_mul]; exact Nat.pow_le_pow_left hnumeral n
  exact le_of_not_gt fun h ↦ (Nat.not_le_of_gt (Nat.pow_lt_pow_left h (by decide))) hpow

end Erdos677
