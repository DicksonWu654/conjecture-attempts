module

public import CoprimeCount
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Tauto

@[expose] public section

open Finset

namespace A074882

private noncomputable def survivors (s : Finset ℕ) (m : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 m).filter (fun j => ∀ p ∈ s, ¬ p ∣ j)

private theorem mem_survivors {s : Finset ℕ} {m j : ℕ} :
    j ∈ survivors s m ↔ (1 ≤ j ∧ j ≤ m) ∧ ∀ p ∈ s, ¬ p ∣ j := by
  classical
  simp [survivors]

private theorem card_survivors_insert {s : Finset ℕ} {p : ℕ}
    (hs : ∀ r ∈ s, Nat.Prime r) (hp : Nat.Prime p) (hps : p ∉ s) (m : ℕ) :
    (survivors (insert p s) m).card + (survivors s (m / p)).card =
      (survivors s m).card := by
  classical
  have split := card_filter_add_card_filter_not (s := survivors s m) (fun j => p ∣ j)
  have noMultiple : (survivors s m).filter (fun j => ¬ p ∣ j) =
      survivors (insert p s) m := by
    ext j
    simp only [mem_filter, mem_survivors, forall_mem_insert]
    tauto
  have cancel {k : ℕ} {r : ℕ} (hr : r ∈ s) :
      (¬ r ∣ p * k) ↔ ¬ r ∣ k := by
    have hrp : ¬ r ∣ p := by
      intro h
      exact hps ((Nat.dvd_prime hp).mp h |>.resolve_left (hs r hr).ne_one ▸ hr)
    rw [(hs r hr).dvd_mul]
    simp [hrp]
  have memMult (k : ℕ) :
      p * k ∈ (survivors s m).filter (fun j => p ∣ j) ↔
        k ∈ survivors s (m / p) := by
    simp only [mem_filter, mem_survivors, dvd_mul_right, and_true]
    rw [Nat.le_div_iff_mul_le hp.pos, mul_comm k p]
    have hpos : 1 ≤ p * k ↔ 1 ≤ k := by
      rw [Nat.one_le_iff_ne_zero, Nat.one_le_iff_ne_zero, mul_ne_zero_iff]
      exact and_iff_right hp.ne_zero
    rw [hpos]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hall r hr
      exact (cancel hr).1 (hall r hr)
    · intro hall r hr
      exact (cancel hr).2 (hall r hr)
  have multiples : (survivors s (m / p)).card =
      ((survivors s m).filter (fun j => p ∣ j)).card := by
    apply card_bij (fun k _ => p * k)
    · exact fun k hk => (memMult k).2 hk
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro j hj
      obtain ⟨k, rfl⟩ := (mem_filter.mp hj).2
      exact ⟨k, (memMult k).1 hj, rfl⟩
  rw [noMultiple, ← multiples, add_comm] at split
  exact split

private def density (s : Finset ℕ) : ℚ :=
  ∏ p ∈ s, (1 - (p : ℚ)⁻¹)

private noncomputable def error (s : Finset ℕ) (x : ℚ) : ℚ :=
  (survivors s ⌊x⌋₊).card - x * density s

private theorem error_empty (x : ℚ) :
    error ∅ x = (⌊x⌋₊ : ℚ) - x := by
  classical
  have h (m : ℕ) : survivors ∅ m = Icc 1 m := by
    ext j
    simp [mem_survivors]
  simp [error, h, density, Nat.card_Icc]

private theorem error_insert {s : Finset ℕ} {p : ℕ}
    (hs : ∀ r ∈ s, Nat.Prime r) (hp : Nat.Prime p) (hps : p ∉ s) (x : ℚ) :
    error (insert p s) x = error s x - error s (x / p) := by
  have hc := card_survivors_insert hs hp hps ⌊x⌋₊
  have hfloor : ⌊x⌋₊ / p = ⌊x / (p : ℚ)⌋₊ := by
    calc
      ⌊x⌋₊ / p = ⌊x / (p : ℚ) * p⌋₊ / p := by
        rw [div_mul_cancel₀ x (Nat.cast_ne_zero.mpr hp.ne_zero)]
      _ = _ := Nat.mul_cast_floor_div_cancel hp.ne_zero _
  rw [hfloor] at hc
  have hcast : ((survivors (insert p s) ⌊x⌋₊).card : ℚ) +
      ((survivors s ⌊x / (p : ℚ)⌋₊).card : ℚ) =
      ((survivors s ⌊x⌋₊).card : ℚ) := by exact_mod_cast hc
  unfold error
  rw [show density (insert p s) = (1 - (p : ℚ)⁻¹) * density s by
    simp [density, prod_insert hps]]
  have hlinear : x * ((1 - (p : ℚ)⁻¹) * density s) =
      x * density s - x / (p : ℚ) * density s := by
    rw [div_eq_mul_inv]
    ring
  linarith only [hcast, hlinear]

private theorem abs_error_lt (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (hne : s.Nonempty) (x : ℚ) (hx : 0 ≤ x) :
    |error s x| < (2 : ℚ) ^ s.card / 2 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp at hne
  | @insert p s hpNot ih =>
    have hp := hs p (mem_insert_self p s)
    have hs' : ∀ r ∈ s, Nat.Prime r := fun r hr => hs r (mem_insert_of_mem hr)
    have hy : 0 ≤ x / (p : ℚ) := by positivity
    rw [error_insert hs' hp hpNot, card_insert_of_notMem hpNot]
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · rw [error_empty, error_empty]
      simp only [card_empty, zero_add, pow_one, div_self (by norm_num : (2 : ℚ) ≠ 0)]
      exact abs_lt.mpr ⟨by linarith [Nat.sub_one_lt_floor x, Nat.floor_le hy],
        by linarith [Nat.floor_le hx, Nat.sub_one_lt_floor (x / (p : ℚ))]⟩
    · calc
        _ ≤ |error s x| + |error s (x / p)| := abs_sub _ _
        _ < (2 : ℚ) ^ s.card / 2 + (2 : ℚ) ^ s.card / 2 :=
          add_lt_add (ih hs' hsne x hx) (ih hs' hsne _ hy)
        _ = _ := by rw [pow_succ]; ring

private theorem sigma_mul_density {n : ℕ} (hn : n ≠ 0) :
    ((∑ d ∈ n.divisors, d : ℕ) : ℚ) * density n.primeFactors =
      ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p - (p : ℚ)⁻¹) := by
  rw [Nat.sum_divisors hn]
  push_cast
  unfold density
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hp0 : (p : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hfac : 1 - (p : ℚ)⁻¹ = ((p : ℚ) - 1) * (p : ℚ)⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hp0, one_mul]
  rw [hfac, ← mul_assoc, geom_sum_mul, pow_succ, sub_mul, mul_assoc,
    mul_inv_cancel₀ hp0, mul_one, one_mul]

private theorem two_factor_deficit {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) {a b : ℚ} (ha : (p : ℚ) ≤ a) (hb : (q : ℚ) ≤ b) :
    2 ≤ a * b - (a - (p : ℚ)⁻¹) * (b - (q : ℚ)⁻¹) := by
  have hp0 : 0 < (p : ℚ) := by exact_mod_cast hp.pos
  have hq0 : 0 < (q : ℚ) := by exact_mod_cast hq.pos
  have hgap : 1 ≤ ((p : ℚ) - (q : ℚ)) ^ 2 := by
    rcases lt_or_gt_of_ne hpq with h | h
    · have hstep : (p : ℚ) + 1 ≤ q := by exact_mod_cast (show p + 1 ≤ q from h)
      nlinarith only [hstep, sq_nonneg ((q : ℚ) - p - 1)]
    · have hstep : (q : ℚ) + 1 ≤ p := by exact_mod_cast (show q + 1 ≤ p from h)
      nlinarith only [hstep, sq_nonneg ((p : ℚ) - q - 1)]
  calc
    (2 : ℚ) ≤ (a * p + b * q - 1) / ((p : ℚ) * q) :=
      (le_div_iff₀ (mul_pos hp0 hq0)).2 (by
        nlinarith only [hgap, mul_le_mul_of_nonneg_right ha hp0.le,
          mul_le_mul_of_nonneg_right hb hq0.le])
    _ = a * b - (a - (p : ℚ)⁻¹) * (b - (q : ℚ)⁻¹) := by
      field_simp [hp0.ne', hq0.ne']
      ring

private theorem density_deficit {n p q : ℕ} (hn : n ≠ 0)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) :
    (2 : ℚ) ^ n.primeFactors.card / 2 ≤
      (n : ℚ) - ((∑ d ∈ n.divisors, d : ℕ) : ℚ) * density n.primeFactors := by
  classical
  let s := n.primeFactors
  let t := (s.erase p).erase q
  have hps : p ∈ s := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
  have hqs : q ∈ s := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩
  have hqs' : q ∈ s.erase p := mem_erase.mpr ⟨hpq.symm, hqs⟩
  have hqinsert : insert q t = s.erase p := insert_erase hqs'
  have hsplit : s = insert p (insert q t) := by rw [hqinsert, insert_erase hps]
  have hpt : p ∉ insert q t := by rw [hqinsert]; exact notMem_erase _ _
  have hqt : q ∉ t := notMem_erase _ _
  have ht {r : ℕ} (hr : r ∈ t) : r ∈ s := mem_of_mem_erase (mem_of_mem_erase hr)
  let a (r : ℕ) : ℚ := (r : ℚ) ^ n.factorization r
  let b (r : ℕ) : ℚ := a r - (r : ℚ)⁻¹
  have htwo {r : ℕ} (hr : r ∈ s) : (2 : ℚ) ≤ r := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hr).two_le
  have ha {r : ℕ} (hr : r ∈ s) : (r : ℚ) ≤ a r := by
    have prime := Nat.prime_of_mem_primeFactors hr
    have hexp := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)
    have hbase : (1 : ℚ) ≤ r := by linarith only [htwo hr]
    simpa [a] using pow_le_pow_right₀ hbase (show 1 ≤ n.factorization r from hexp)
  have hb {r : ℕ} (hr : r ∈ s) : 0 ≤ b r ∧ b r ≤ a r := by
    have hpos : (0 : ℚ) < r := by linarith only [htwo hr]
    have hinv : (r : ℚ)⁻¹ ≤ 1 := by
      rw [← one_div, div_le_iff₀ hpos, one_mul]
      linarith only [htwo hr]
    exact ⟨sub_nonneg.mpr (by linarith only [ha hr, htwo hr, hinv]),
      sub_le_self _ (inv_nonneg.mpr hpos.le)⟩
  have htwoProd : (2 : ℚ) ^ t.card ≤ ∏ r ∈ t, a r := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by norm_num) (fun _ hr => (htwo (ht hr)).trans (ha (ht hr)))
  have haProd : 0 ≤ ∏ r ∈ t, a r := prod_nonneg (fun r _ => by dsimp [a]; positivity)
  have hbProd : ∏ r ∈ t, b r ≤ ∏ r ∈ t, a r :=
    prod_le_prod₀ (fun _ hr => (hb (ht hr)).1) (fun _ hr => (hb (ht hr)).2)
  have hpair : 2 ≤ a p * a q - b p * b q :=
    two_factor_deficit hp hq hpq (ha hps) (ha hqs)
  have hnProd : (n : ℚ) = ∏ r ∈ s, a r := by
    dsimp [s, a]
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
  change (2 : ℚ) ^ s.card / 2 ≤
    (n : ℚ) - ((∑ d ∈ n.divisors, d : ℕ) : ℚ) * density s
  rw [hnProd, show ((∑ d ∈ n.divisors, d : ℕ) : ℚ) * density s =
      ∏ r ∈ s, b r from sigma_mul_density hn, hsplit]
  simp only [prod_insert hpt, prod_insert hqt, card_insert_of_notMem hpt,
    card_insert_of_notMem hqt, pow_succ]
  calc
    _ = 2 * (2 : ℚ) ^ t.card := by ring
    _ ≤ 2 * ∏ r ∈ t, a r := mul_le_mul_of_nonneg_left htwoProd (by norm_num)
    _ ≤ (a p * a q - b p * b q) * ∏ r ∈ t, a r :=
      mul_le_mul_of_nonneg_right hpair haProd
    _ = a p * (a q * ∏ r ∈ t, a r) - (b p * b q) * ∏ r ∈ t, a r := by ring
    _ ≤ _ := by
      rw [← mul_assoc (b p)]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hbProd
        (mul_nonneg (hb hps).1 (hb hqs).1)) _

theorem a074882 :
    ∀ n p q : ℕ, 0 < n → Nat.Prime p → Nat.Prime q → p ≠ q →
      p ∣ n → q ∣ n → coprimeThroughSigma n < n := by
  classical
  intro n p q hn hp hq hpq hpn hqn
  let m := ∑ d ∈ n.divisors, d
  have hset : (Icc 1 m).filter (fun j => j.Coprime n) = survivors n.primeFactors m := by
    ext j
    simp only [mem_filter, mem_Icc, mem_survivors, and_congr_right_iff]
    intro _
    constructor
    · intro hj r hr hdiv
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨r, Nat.prime_of_mem_primeFactors hr, hdiv, Nat.dvd_of_mem_primeFactors hr⟩) hj
    · intro hj
      by_contra h
      obtain ⟨r, hr, hrj, hrn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact hj r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.ne'⟩) hrj
  have hne : n.primeFactors.Nonempty := ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩⟩
  have h := abs_error_lt n.primeFactors (fun _ => Nat.prime_of_mem_primeFactors)
    hne (m : ℚ) (by positivity)
  have upper := (abs_lt.mp h).2
  simp only [error, Nat.floor_natCast] at upper
  have deficit := density_deficit hn.ne' hp hq hpq hpn hqn
  change (2 : ℚ) ^ n.primeFactors.card / 2 ≤
    (n : ℚ) - (m : ℚ) * density n.primeFactors at deficit
  have bound : ((survivors n.primeFactors m).card : ℚ) < n :=
    by linarith only [upper, deficit]
  change ((Icc 1 m).filter (fun j => j.Coprime n)).card < n
  rw [hset]
  exact_mod_cast bound

end A074882
