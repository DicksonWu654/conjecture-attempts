module

public import SignedTriangle
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace A366561

private abbrev residueGcd {n : ℕ} (u : ZMod n) : ℕ := u.val.gcd n

private def sign (a : ℕ) : ℤ := (-1)^a

private theorem residueGcd_intCast {n : ℕ} [NeZero n] (a : ℤ) :
    residueGcd (a : ZMod n) = Int.gcd a n := by
  have h := Int.gcd_emod a (n : ℤ)
  rw [← ZMod.val_intCast] at h
  exact h

private theorem residueGcd_mul {n : ℕ} (u v : ZMod n) :
    residueGcd (u * v) = (u.val * v.val).gcd n := by
  rw [residueGcd, ZMod.val_mul, ← Nat.gcd_rec, Nat.gcd_comm]

private theorem gcd_product (u v n : ℕ) (hn : 0 < n) :
    (u * v).gcd n = u.gcd n * v.gcd (n / u.gcd n) := by
  let g := u.gcd n
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hn
  have hu : g * (u / g) = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hN : g * (n / g) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hc : Nat.Coprime (u / g) (n / g) := Nat.coprime_div_gcd_div_gcd hg
  have he : u * v = g * (u / g * v) := by rw [← mul_assoc, hu]
  change (u * v).gcd n = g * v.gcd (n / g)
  conv_lhs => rw [he, ← hN]
  rw [Nat.gcd_mul_left, hc.gcd_mul_left_cancel]

private theorem card_gcd_range (a b t : ℕ) (ht : t ∣ a) :
    ((range (a * b)).filter (fun j => j.gcd a = t)).card =
      b * Nat.totient (a / t) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have eq : ∀ j : ℕ, (a * b + j).gcd a = j.gcd a := by
      intro j
      rw [Nat.gcd_mul_left_add_left]
    simp only [mul_add, mul_one, add_mul, one_mul] at *
    simp only [card_eq_sum_ones, sum_filter] at ih ⊢
    rw [sum_range_add, ih]
    congr 1
    simp_rw [eq, Nat.gcd_comm _ a]
    rw [← sum_filter, ← card_eq_sum_ones, ← Nat.totient_div_of_dvd ht]

private theorem card_gcd_lift {n a b t : ℕ} [NeZero n] (hn : n = a * b) (ht : t ∣ a) :
    ((univ : Finset (ZMod n)).filter (fun j => j.val.gcd a = t)).card =
      b * Nat.totient (a / t) := by
  rw [← card_gcd_range a b t ht, ← hn]
  refine card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_range.mpr x.val_lt, (mem_filter.mp hx).2⟩
  · intro x _ y _ h
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun v : ℕ => (v : ZMod n)) h
  · intro y hy
    have h := ZMod.val_natCast_of_lt (n := n) (mem_range.mp (mem_filter.mp hy).1)
    refine ⟨(y : ZMod n), mem_filter.mpr ⟨mem_univ _, ?_⟩, h⟩
    rw [h]
    exact (mem_filter.mp hy).2

private def productPairs (n k : ℕ) [NeZero n] : Finset (ZMod n × ZMod n) :=
  univ.filter fun p => residueGcd (p.1 * p.2) = k

private def weightedCount (n k : ℕ) [NeZero n] : ℤ :=
  ∑ p ∈ productPairs n k, sign (residueGcd p.1)

private theorem gcd_first_dvd {n k : ℕ} [NeZero n] {p : ZMod n × ZMod n}
    (hp : p ∈ productPairs n k) : residueGcd p.1 ∣ k := by
  have h := (mem_filter.mp hp).2
  rw [residueGcd_mul, gcd_product _ _ _ (NeZero.pos n)] at h
  exact ⟨_, h.symm⟩

private theorem weightedCount_eval {n k : ℕ} [NeZero n] (hk : 0 < k) (hkn : k ∣ n) :
    weightedCount n k = (Nat.totient (n / k) : ℤ) *
      ∑ g ∈ k.divisors, sign g * (g : ℤ) * (Nat.totient (n / g) : ℤ) := by
  classical
  have hm : (↑(productPairs n k) : Set (ZMod n × ZMod n)).MapsTo
      (fun p => residueGcd p.1) (↑k.divisors : Set ℕ) := by
    intro p hp
    exact Nat.mem_divisors.mpr ⟨gcd_first_dvd hp, hk.ne'⟩
  rw [weightedCount, ← sum_fiberwise_of_maps_to hm, mul_sum]
  refine sum_congr rfl fun g hg => ?_
  have hgk := Nat.dvd_of_mem_divisors hg
  have hg0 := Nat.pos_of_dvd_of_pos hgk hk
  have hgn := hgk.trans hkn
  have hgt : k / g ∣ n / g := by
    obtain ⟨m, hm⟩ := hkn
    use m
    calc
      n / g = k * m / g := by rw [hm]
      _ = (g * (k / g)) * m / g := by rw [Nat.mul_div_cancel' hgk]
      _ = (k / g) * m := by rw [mul_assoc, Nat.mul_div_cancel_left _ hg0]
  have hd : n / g / (k / g) = n / k := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hgk]
  have hf :
      (productPairs n k).filter (fun p => residueGcd p.1 = g) =
      ((univ : Finset (ZMod n)).filter (fun u => residueGcd u = g)) ×ˢ
      ((univ : Finset (ZMod n)).filter (fun v => v.val.gcd (n / g) = k / g)) := by
    ext p
    simp only [productPairs, mem_filter, mem_univ, true_and, mem_product]
    rw [and_comm]
    refine and_congr_right fun hu => ?_
    rw [residueGcd_mul, gcd_product _ _ _ (NeZero.pos n)]
    rw [show p.1.val.gcd n = g from hu]
    conv_lhs => rw [← Nat.mul_div_cancel' hgk]
    exact mul_right_inj' hg0.ne'
  have hu := card_gcd_lift (n := n) (a := n) (b := 1) (by simp) hgn
  have hv := card_gcd_lift (n := n) (a := n / g) (b := g)
    (by rw [mul_comm, Nat.mul_div_cancel' hgn]) hgt
  simp only [one_mul] at hu
  have hw (p : ZMod n × ZMod n)
      (hp : p ∈ (productPairs n k).filter (fun p => residueGcd p.1 = g)) :
      sign (residueGcd p.1) = sign g := congrArg sign (mem_filter.mp hp).2
  rw [sum_congr rfl hw, sum_const, nsmul_eq_mul, hf, card_product]
  rw [hu, hv, hd]
  push_cast
  ring

private theorem natCard_filter {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Nat.card {x // P x} = ((univ : Finset α).filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem card_two_kernel (n : ℕ) [NeZero n] :
    Nat.card {y : ZMod n // (2 : ZMod n) * y = 0} = n.gcd 2 := by
  let g := Nat.gcd 2 n
  let a := n / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos n)
  have hgn : g ∣ n := Nat.gcd_dvd_right _ _
  have hN : a * g = n := Nat.div_mul_cancel hgn
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hgn) hg
  have h (y : ZMod n) : (2 : ZMod n) * y = 0 ↔ y.val.gcd a = a := by
    have hn : n ∣ 2 * y.val ↔ (2 * y.val).gcd n = n :=
      ⟨Nat.gcd_eq_right, fun h =>
        (congrArg (fun d : ℕ => d ∣ 2 * y.val) h).mp (Nat.gcd_dvd_left _ _)⟩
    calc
      (2 : ZMod n) * y = 0 ↔ n ∣ 2 * y.val := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using
          ZMod.natCast_eq_zero_iff (2 * y.val) n
      _ ↔ (2 * y.val).gcd n = n := hn
      _ ↔ y.val.gcd a = a := by
        rw [gcd_product _ _ _ (NeZero.pos n)]
        change g * y.val.gcd a = n ↔ _
        conv_lhs => rhs; rw [← hN, mul_comm a g]
        exact Nat.mul_right_inj hg.ne'
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), natCard_filter,
    card_gcd_lift hN.symm (dvd_refl a), Nat.div_self ha, Nat.totient_one, mul_one]
  exact Nat.gcd_comm _ _

private def parityMap {n : ℕ} (hn : Even n) : ZMod n →+* ZMod 2 :=
  ZMod.castHom hn.two_dvd (ZMod 2)

private theorem parityMap_zero {n : ℕ} [NeZero n] (hn : Even n) (x : ZMod n) :
    parityMap hn x = 0 ↔ Even x.val := by
  rw [parityMap, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  exact even_iff_two_dvd.symm

private theorem parityMap_eq {n : ℕ} [NeZero n] (hn : Even n) (u v : ZMod n) :
    parityMap hn v = parityMap hn u ↔ (Even u.val ↔ Even v.val) := by
  rw [← parityMap_zero hn u, ← parityMap_zero hn v]
  refine ⟨fun h => h ▸ Iff.rfl, fun h => ?_⟩
  set x := parityMap hn v
  set y := parityMap hn u
  have hx : x.val < 2 := x.val_lt
  have hy : y.val < 2 := y.val_lt
  rw [← ZMod.val_eq_zero, ← ZMod.val_eq_zero] at h
  have hval : x.val = y.val := by omega
  simpa only [ZMod.natCast_zmod_val] using congrArg (fun a : ℕ => (a : ZMod 2)) hval

private theorem exists_double {n : ℕ} [NeZero n] (u v : ZMod n) :
    (∃ y : ZMod n, (2 : ZMod n) * y = v - u) ↔
      ¬ Even n ∨ (Even u.val ↔ Even v.val) := by
  by_cases hn : Even n
  · simp only [hn, not_true_eq_false, false_or]
    rw [← parityMap_eq hn]
    constructor
    · rintro ⟨y, hy⟩
      have h := congrArg (parityMap hn) hy
      simp only [map_mul, map_ofNat, map_sub] at h
      have ht : (2 : ZMod 2) = 0 := by decide
      simpa only [ht, zero_mul, eq_comm (a := (0 : ZMod 2)), sub_eq_zero] using h
    · intro h
      have hz : parityMap hn (v - u) = 0 := by rw [map_sub, h, sub_self]
      obtain ⟨c, hc⟩ := (parityMap_zero hn (v - u)).mp hz
      refine ⟨(c : ZMod n), ?_⟩
      rw [← ZMod.natCast_zmod_val (v - u), hc, Nat.cast_add, two_mul]
  · simp only [hn, not_false_eq_true, true_or, iff_true]
    let c : ℕ := (n + 1) / 2
    have hodd := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hn)
    have hc : 2 * c = n + 1 := by dsimp [c]; omega
    have hc' : (2 : ZMod n) * (c : ZMod n) = 1 := by
      have h := congrArg (fun a : ℕ => (a : ZMod n)) hc
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
        ZMod.natCast_self, zero_add] using h
    exact ⟨(c : ZMod n) * (v - u), by rw [← mul_assoc, hc', one_mul]⟩

private def squareMap {n : ℕ} (p : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (p.1 - p.2, p.1 + p.2)

private def squareFiberEquiv {n : ℕ} (p : ZMod n × ZMod n) :
    {q // squareMap q = p} ≃ {y : ZMod n // (2 : ZMod n) * y = p.2 - p.1} where
  toFun q := ⟨q.val.2, by
    have hu : q.val.1 - q.val.2 = p.1 := congrArg Prod.fst q.property
    have hv : q.val.1 + q.val.2 = p.2 := congrArg Prod.snd q.property
    rw [← hv, ← hu]
    ring⟩
  invFun y := ⟨(p.1 + y.val, y.val), by
    apply Prod.ext
    · change p.1 + y.val - y.val = p.1
      simp
    · change p.1 + y.val + y.val = p.2
      calc
        p.1 + y.val + y.val = (2 : ZMod n) * y.val + p.1 := by ring
        _ = p.2 := by rw [y.property, sub_add_cancel]⟩
  left_inv q := by
    have h : q.val.1 - q.val.2 = p.1 := congrArg Prod.fst q.property
    apply Subtype.ext
    apply Prod.ext
    · change p.1 + q.val.2 = q.val.1
      rw [← h]
      simp
    · rfl
  right_inv _ := rfl

private def translateDoubleFiber {n : ℕ} {w : ZMod n} (y₀ : ZMod n)
    (hy₀ : (2 : ZMod n) * y₀ = w) :
    {y : ZMod n // (2 : ZMod n) * y = w} ≃ {y : ZMod n // (2 : ZMod n) * y = 0} where
  toFun y := ⟨y.val - y₀, by rw [mul_sub, y.property, hy₀, sub_self]⟩
  invFun y := ⟨y.val + y₀, by rw [mul_add, y.property, hy₀, zero_add]⟩
  left_inv y := by apply Subtype.ext; exact sub_add_cancel y.val y₀
  right_inv y := by apply Subtype.ext; exact add_sub_cancel_right y.val y₀

private theorem card_square_fiber {n : ℕ} [NeZero n] (p : ZMod n × ZMod n) :
    Nat.card {q // squareMap q = p} =
      if ¬ Even n ∨ (Even p.1.val ↔ Even p.2.val) then n.gcd 2 else 0 := by
  rw [Nat.card_congr (squareFiberEquiv p)]
  split
  · rename_i h
    obtain ⟨y, hy⟩ := (exists_double p.1 p.2).mpr h
    rw [Nat.card_congr (translateDoubleFiber y hy), card_two_kernel]
  · rename_i h
    let : IsEmpty {y : ZMod n // (2 : ZMod n) * y = p.2 - p.1} :=
      ⟨fun y => h ((exists_double p.1 p.2).mp ⟨y.val, y.property⟩)⟩
    exact Nat.card_of_isEmpty

private def squarePairs (n k : ℕ) [NeZero n] : Finset (ZMod n × ZMod n) :=
  univ.filter fun p => residueGcd (p.1^2 - p.2^2) = k

private theorem product_squareMap {n : ℕ} (p : ZMod n × ZMod n) :
    (squareMap p).1 * (squareMap p).2 = p.1^2 - p.2^2 := by
  dsimp [squareMap]
  ring

private theorem card_squarePairs {n k : ℕ} [NeZero n] :
    (squarePairs n k).card =
      ∑ p ∈ productPairs n k,
        if ¬ Even n ∨ (Even p.1.val ↔ Even p.2.val) then n.gcd 2 else 0 := by
  have hm : (↑(squarePairs n k) : Set (ZMod n × ZMod n)).MapsTo
      squareMap (↑(productPairs n k) : Set (ZMod n × ZMod n)) := by
    intro p hp
    simpa only [Finset.mem_coe, squarePairs, productPairs, mem_filter, mem_univ, true_and,
      product_squareMap] using hp
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_congr rfl fun p hp => ?_
  rw [← card_square_fiber, natCard_filter]
  congr 1
  ext q
  simp only [squarePairs, mem_filter, mem_univ, true_and]
  refine and_iff_right_of_imp fun h => ?_
  have hprod := (mem_filter.mp hp).2
  rwa [← h, product_squareMap] at hprod

private theorem sign_eq (a : ℕ) : sign a = if Even a then 1 else -1 := by
  unfold sign
  split
  · exact Even.neg_one_pow ‹Even a›
  · exact (Nat.not_even_iff_odd.mp ‹¬ Even a›).neg_one_pow

private theorem parity_weight {n k : ℕ} [NeZero n] (hkn : k ∣ n)
    (p : ZMod n × ZMod n) (hp : p ∈ productPairs n k) :
    2 * (if ¬ Even n ∨ (Even p.1.val ↔ Even p.2.val) then (n.gcd 2 : ℤ) else 0) =
      (n.gcd 2 : ℤ) * sign k * (sign (residueGcd p.1) + sign (residueGcd p.2)) := by
  have hg (a : ℕ) (h : Even n) : Even (a.gcd n) ↔ Even a := by
    simp only [even_iff_two_dvd, Nat.dvd_gcd_iff, h.two_dvd, and_true]
  by_cases hn : Even n
  · have hke : Even k ↔ Even p.1.val ∨ Even p.2.val := by
      rw [← (mem_filter.mp hp).2, residueGcd_mul, hg _ hn, Nat.even_mul]
    by_cases hu : Even p.1.val <;> by_cases hv : Even p.2.val <;>
      simp [hn, sign_eq, residueGcd, hg _ hn, hke, hu, hv] <;> ring
  · have hd (a : ℕ) (ha : a ∣ n) : ¬ Even a :=
      fun he => hn (even_iff_two_dvd.mpr (he.two_dvd.trans ha))
    simp [hn, sign_eq, residueGcd, hd k hkn, hd _ (Nat.gcd_dvd_right _ _)]
    ring

private theorem sum_sign_second {n k : ℕ} [NeZero n] :
    (∑ p ∈ productPairs n k, sign (residueGcd p.2)) = weightedCount n k := by
  unfold weightedCount
  refine Finset.sum_equiv (Equiv.prodComm (ZMod n) (ZMod n)) ?_ (fun _ _ => rfl)
  intro p
  simp only [productPairs, mem_filter, mem_univ, true_and, Equiv.prodComm_apply, Prod.swap]
  rw [mul_comm]

private theorem squarePairs_eval {n k : ℕ} [NeZero n] (hkn : k ∣ n) :
    ((squarePairs n k).card : ℤ) = (n.gcd 2 : ℤ) * sign k * weightedCount n k := by
  rw [card_squarePairs, Nat.cast_sum]
  simp only [apply_ite (Nat.cast (R := ℤ)), Nat.cast_zero]
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  rw [mul_sum]
  calc
    _ = ∑ p ∈ productPairs n k, (n.gcd 2 : ℤ) * sign k *
        (sign (residueGcd p.1) + sign (residueGcd p.2)) :=
      sum_congr rfl fun p hp => parity_weight hkn p hp
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, sum_sign_second]
      change (n.gcd 2 : ℤ) * sign k * (weightedCount n k + weightedCount n k) = _
      ring

private theorem sum_positive {n : ℕ} [NeZero n] (f : ZMod n → ℕ) :
    (∑ a ∈ Icc 1 n, f (a : ZMod n)) = ∑ z : ZMod n, f z := by
  refine sum_bij (fun a _ => (a : ZMod n)) (fun _ _ => mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · have hval (a : ℕ) (ha : a ∈ Icc 1 n) : ((a : ZMod n) - 1).val = a - 1 := by
      have ⟨hl, hr⟩ := mem_Icc.mp ha
      rw [← Nat.cast_one, ← Nat.cast_sub hl, ZMod.val_natCast_of_lt (by omega)]
    intro a ha b hb h
    have h' := congrArg (fun x : ZMod n => (x - 1).val) h
    change ((a : ZMod n) - 1).val = ((b : ZMod n) - 1).val at h'
    rw [hval a ha, hval b hb] at h'
    have ha' := (mem_Icc.mp ha).1
    have hb' := (mem_Icc.mp hb).1
    omega
  · intro z _
    let r := (z - 1).val
    have hr : r < n := (z - 1).val_lt
    refine ⟨r + 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Nat.cast_succ, show (r : ZMod n) = z - 1 from ZMod.natCast_zmod_val _]
    exact sub_add_cancel _ _

private theorem triangle_card {n : ℕ} [NeZero n] (k : ℕ) :
    triangle n k = (squarePairs n k).card := by
  unfold triangle
  rw [sum_comm]
  simp_rw [← residueGcd_intCast (n := n), Int.cast_sub, Int.cast_pow, Int.cast_natCast]
  let f := fun x y : ZMod n => if residueGcd (x^2 - y^2) = k then (1 : ℕ) else 0
  change (∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n, f x y) = _
  calc
    _ = ∑ x ∈ Icc 1 n, ∑ y : ZMod n, f x y :=
      sum_congr rfl fun x _ => sum_positive (f x)
    _ = ∑ x : ZMod n, ∑ y : ZMod n, f x y := sum_positive (fun x => ∑ y : ZMod n, f x y)
    _ = _ := by
      rw [squarePairs, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]

private theorem reindex_divisors {n k : ℕ} (hk : 0 < k) (hkn : k ∣ n) :
    (∑ g ∈ k.divisors, sign g * (g : ℤ) * (Nat.totient (n / g) : ℤ)) =
    ∑ d ∈ k.divisors, sign (k / d) * ((k / d : ℕ) : ℤ) *
      (Nat.totient (d * n / k) : ℤ) := by
  calc
    _ = ∑ d ∈ k.divisors, sign (k / d) * ((k / d : ℕ) : ℤ) *
        (Nat.totient (n / (k / d)) : ℤ) := (Nat.sum_div_divisors k _).symm
    _ = _ := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨m, hm⟩ := hkn
      have hdk := Nat.dvd_of_mem_divisors hd
      have hd0 := Nat.pos_of_dvd_of_pos hdk hk
      have hg0 := Nat.div_pos (Nat.le_of_dvd hk hdk) hd0
      have hleft : n / (k / d) = d * m := by
        apply Nat.div_eq_of_eq_mul_left hg0
        calc
          n = k * m := hm
          _ = (d * (k / d)) * m := by rw [Nat.mul_div_cancel' hdk]
          _ = (d * m) * (k / d) := by ring
      have hright : d * n / k = d * m := by
        apply Nat.div_eq_of_eq_mul_left hk
        rw [hm]
        ring
      rw [hleft, hright]

theorem signed_divisor_sum (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (hkn : k ∣ n) :
    (triangle n k : ℤ) =
      (Nat.gcd n 2 : ℤ) * (-1 : ℤ)^k * (Nat.totient (n / k) : ℤ) *
        Finset.sum (Nat.divisors k) (fun d =>
          (-1 : ℤ)^(k / d) * ((k / d : ℕ) : ℤ) * (Nat.totient (d * n / k) : ℤ)) := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [triangle_card, squarePairs_eval hkn, weightedCount_eval hk hkn,
    reindex_divisors hk hkn, ← mul_assoc]
  rfl

theorem eq_zero_of_not_dvd (n k : ℕ) (hkn : ¬ k ∣ n) : triangle n k = 0 := by
  unfold triangle
  refine sum_eq_zero fun y _ => sum_eq_zero fun x _ => ?_
  refine ite_eq_right fun h => hkn ?_
  rw [← h]
  exact Int.gcd_dvd_natAbs_right _ _

theorem signed_triangle (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    (triangle n k : ℤ) =
      (Nat.gcd n 2 : ℤ) * (-1 : ℤ)^k * (totientTriangle n k : ℤ) *
        Finset.sum (Nat.divisors k) (fun d =>
          (-1 : ℤ)^(k / d) * ((k / d : ℕ) : ℤ) * (totientTriangle (d * n) k : ℤ)) := by
  by_cases hkn : k ∣ n
  · rw [signed_divisor_sum n k hn hk hkn]
    simp [totientTriangle, hkn, dvd_mul_of_dvd_right hkn]
  · simp [eq_zero_of_not_dvd n k hkn, totientTriangle, hkn]

theorem zero_iff_counterexample : triangle 4 2 = 0 ∧ 2 ∣ (4 : ℕ) := by decide

theorem zero_iff_false :
    ¬ ∀ n k : ℕ, 0 < n → 1 ≤ k → k ≤ n → (triangle n k = 0 ↔ ¬ k ∣ n) := by
  intro h
  exact (h 4 2 (by decide) (by decide) (by decide)).mp zero_iff_counterexample.1
    zero_iff_counterexample.2

end A366561
