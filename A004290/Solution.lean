module

public import DecimalRecord

@[expose] public section

namespace OeisA4290

open DecimalBlocks

theorem benchmark (k : ℕ) : a (10 ^ k - 1) = repunit (9 * k) := by
  cases k with
  | zero => simpa [repunit] using a_0
  | succ k =>
    apply IsLeast.csInf_eq
    obtain ⟨hd, hb⟩ := benchmark_admissible (k + 1)
    exact ⟨⟨repunit_pos (by omega), hd, hb⟩, fun m hm => benchmark_minimal hm.1 hm.2.1 hm.2.2⟩

theorem benchmark_closed_form (k : ℕ) : a (10 ^ k - 1) = (10 ^ (9 * k) - 1) / 9 := by
  rw [benchmark]
  have := repunit_formula (9 * k)
  omega

theorem least_multiple_mem {n : ℕ} (hn : 0 < n) :
    0 < a n ∧ n ∣ a n ∧ binaryDigits (a n) := by
  obtain ⟨m, hm, hd, hb, _⟩ := small_multiple hn
  exact Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ n ∣ m ∧ binaryDigits m}) ⟨m, hm, hd, hb⟩

theorem record_iff {k n : ℕ} (hn : 0 < n) :
    a n < a (10 ^ k - 1) ↔
      ∃ f : ℕ → ℕ, (∀ i < 9 * k, f i ≤ 1) ∧ (∃ i < 9 * k, 0 < f i) ∧
        (∃ i < 9 * k, f i = 0) ∧ n ∣ value (9 * k) f := by
  rw [benchmark]
  constructor
  · intro h
    have hr := repunit_formula (9 * k)
    obtain ⟨f, he, hf⟩ := exists_digits (m := a n) (l := 9 * k) (by omega)
    obtain ⟨ha, hd, hb⟩ := least_multiple_mem hn
    have hl := fun i (hi : i < 9 * k) => (hf i hi).2 hb
    rw [← he] at ha h hd
    obtain ⟨j, hj, hz⟩ := (below_repunit hl).1 h
    exact ⟨f, hl, (value_positive f).1 ha, ⟨j, hj, by omega⟩, hd⟩
  · rintro ⟨f, hl, hp, ⟨j, hj, hz⟩, hd⟩
    have hle : a n ≤ value (9 * k) f :=
      Nat.sInf_le (s := {m : ℕ | 0 < m ∧ n ∣ m ∧ binaryDigits m})
        ⟨(value_positive f).2 hp, hd, binary_value hl⟩
    exact hle.trans_lt ((below_repunit hl).2 ⟨j, hj, by omega⟩)

theorem record_zero (k : ℕ) (hk : 0 < k) : a 0 < a (10 ^ k - 1) := by
  rw [a_0, benchmark]
  exact repunit_pos (by omega)

theorem record_at_exponent_zero : ∀ n < 10 ^ 0 - 1, a n < a (10 ^ 0 - 1) := by simp

theorem record_for_divisor {n k : ℕ} (hlt : n < 10 ^ k - 1) (hd : n ∣ 10 ^ k - 1) :
    a n < a (10 ^ k - 1) := by
  have hn : 0 < n := by
    by_contra! hn
    have hz : n = 0 := by omega
    have : 10 ^ k - 1 = 0 := by simpa [hz] using hd
    omega
  obtain ⟨f, hl, he⟩ := unfold_digits (k := k) (m := n) (by omega)
  have hp := (fold_positive f).1 (he.symm ▸ hn)
  have hr := repunit_formula k
  obtain ⟨j, hj, hj'⟩ := (below_fold hl).1 (by omega)
  apply (record_iff hn).2
  exact ⟨f, hl, hp, ⟨j, hj, by omega⟩, ((fold_mod k _ f).dvd_iff hd).2 (he.symm ▸ dvd_rfl)⟩

theorem record_for_small {n k : ℕ} (hn : n < 9 * k) : a n < a (10 ^ k - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn'
  · exact record_zero k (by omega)
  obtain ⟨m, hp, hd, hb, hm⟩ := small_multiple hn'
  rw [benchmark]
  have hle : a n ≤ m := Nat.sInf_le (s := {m : ℕ | 0 < m ∧ n ∣ m ∧ binaryDigits m}) ⟨hp, hd, hb⟩
  exact (hle.trans hm).trans_lt (repunit_strict hn)

theorem record_at_one : ∀ n < 10 ^ 1 - 1, a n < a (10 ^ 1 - 1) :=
  fun _ hn => record_for_small (by simpa using hn)

theorem record_of_base_divisor {t k n : ℕ} (ht : 0 < t) (htk : t ≤ k)
    (h : n ∣ 10 ^ t - 1) (hn : n < 10 ^ k - 1) : a n < a (10 ^ k - 1) := by
  have hpow : 1 < 10 ^ t := Nat.one_lt_pow ht.ne' (by decide)
  have hpos : 0 < 10 ^ t - 1 := by omega
  have hle := Nat.le_of_dvd hpos h
  rcases hle.lt_or_eq with hproper | he
  · exact (record_for_divisor hproper h).trans_le (by
      rw [benchmark, benchmark]
      exact repunit_strict.monotone (by omega))
  · subst n
    have : t < k := by
      by_contra! hge
      have heq : t = k := by omega
      simp [heq] at hn
    rw [benchmark, benchmark]
    exact repunit_strict (by omega)

theorem record_of_plus_divisor {n k t : ℕ} (hk : 0 < k) (ht : t < 9 * k)
    (h : n ∣ 10 ^ t + 1) : a n < a (10 ^ k - 1) := by
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · have hle := Nat.le_of_dvd (by decide : 0 < 10 ^ 0 + 1) h
    apply record_for_small
    norm_num at hle
    omega
  have hone : binaryDigits (10 ^ t + 1) := by
    have eq : 10 ^ t + 1 = 1 + 10 * (10 ^ (t - 1) * 1) := by
      have he : t = t - 1 + 1 := by omega
      conv_lhs => rw [he, pow_succ]
      ring
    intro d hd
    rw [eq, Nat.digits_add 10 (by decide) _ _ (by decide) (Or.inl (by decide)),
      Nat.digits_base_pow_mul (by decide) (by decide), Nat.digits_of_lt 10 1 (by decide) (by decide)] at hd
    rcases List.mem_cons.mp hd with rfl | hh
    · exact Or.inr rfl
    rcases List.mem_append.mp hh with hz | ho
    · exact Or.inl (List.mem_replicate.mp hz).2
    · exact Or.inr (List.mem_singleton.mp ho)
  have hle : a n ≤ 10 ^ t + 1 := Nat.sInf_le
    (s := {m : ℕ | 0 < m ∧ n ∣ m ∧ binaryDigits m}) ⟨by positivity, h, hone⟩
  rw [benchmark]
  apply hle.trans_lt
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt ht) with hlt | he
  · have hrep := repunit_formula (t + 1)
    rw [pow_succ] at hrep
    have ht10 : 10 ≤ 10 ^ t := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 10) htpos)
    exact lt_of_le_of_lt (by omega : 10 ^ t + 1 ≤ repunit (t + 1)) (repunit_strict hlt)
  · have hrep := repunit_formula (t + 1)
    rw [← he]
    rw [pow_succ] at hrep
    have ht2 : 2 ≤ t := by omega
    have hpow : 10 ^ 2 ≤ 10 ^ t := Nat.pow_le_pow_right (by decide) ht2
    change 100 ≤ 10 ^ t at hpow
    change 10 ^ t + 1 < repunit (t + 1)
    omega

theorem record_of_reachable {n k t : ℕ} (hn : 0 < n) (ht : t + 1 < 9 * k)
    (h : (n - 10 ^ t % n) % n ∈ subsetResidues n t) : a n < a (10 ^ k - 1) := by
  obtain ⟨f, hf, he⟩ := mem_subsetResidues.mp h
  let g (i : ℕ) := if i = t then 1 else f i
  have hg : ∀ i < t + 1, g i ≤ 1 := by
    intro i hi
    by_cases heq : i = t
    · simp [g, heq]
    · simpa [g, heq] using hf i (by omega)
  have hv : value t g = value t f := Finset.sum_congr rfl (fun i hi => by
    simp [g, Nat.ne_of_lt (Finset.mem_range.mp hi)])
  have hv' : value (t + 1) g = value t f + 10 ^ t := by
    calc
      value (t + 1) g = value t g + g t * 10 ^ t := Finset.sum_range_succ _ _
      _ = value t f + 10 ^ t := by rw [hv, show g t = 1 by simp [g], one_mul]
  have hd : n ∣ value (t + 1) g := by
    have hm := Nat.mod_lt (10 ^ t) hn
    rw [Nat.dvd_iff_mod_eq_zero, hv', Nat.add_mod, ← he, Nat.mod_add_mod]
    rw [Nat.sub_add_cancel (Nat.le_of_lt hm), Nat.mod_self]
  have hm : value (t + 1) g ≤ repunit (t + 1) := by
    apply Finset.sum_le_sum
    intro i hi
    simpa using Nat.mul_le_mul_right (10 ^ i) (hg i (Finset.mem_range.mp hi))
  have hle : a n ≤ value (t + 1) g := Nat.sInf_le
    (s := {m : ℕ | 0 < m ∧ n ∣ m ∧ binaryDigits m})
    ⟨by rw [hv']; positivity, hd, binary_value hg⟩
  rw [benchmark]
  exact (hle.trans hm).trans_lt (repunit_strict ht)

theorem record_of_double {n k t : ℕ} (hn : 0 < n) (ht : 0 < t) (hsize : n < 10 ^ t)
    (hlen : 4 * t < 9 * k) (h : 10 ^ t ≡ 2 [MOD n]) : a n < a (10 ^ k - 1) := by
  obtain ⟨f, hf, hc, hp⟩ := encode_mod_two ht hsize h
  have hm : value (4 * t) f ≤ repunit (4 * t) := by
    apply Finset.sum_le_sum
    intro i hi
    simpa using Nat.mul_le_mul_right (10 ^ i) (hf i (Finset.mem_range.mp hi))
  have hle : a n ≤ value (4 * t) f := Nat.sInf_le
    (s := {m : ℕ | 0 < m ∧ n ∣ m ∧ binaryDigits m})
    ⟨hp hn, (hc.dvd_iff dvd_rfl).2 dvd_rfl, binary_value hf⟩
  rw [benchmark]
  exact (hle.trans hm).trans_lt (repunit_strict hlen)

theorem prime_power_benchmark_divisor {p e k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hk : 0 < k) (hd : p ^ e ∣ a (10 ^ k - 1)) : a (p ^ e) < a (10 ^ k - 1) := by
  let t := 3 * k
  have hlen : 9 * k = 3 * t := by dsimp [t]; omega
  have ht : 2 ≤ t := by dsimp [t]; omega
  let c := 1 + 10 ^ t + 10 ^ (2 * t)
  rw [benchmark, hlen] at hd ⊢
  rw [repunit_three_blocks] at hd
  change p ^ e ∣ repunit t * c at hd
  by_cases hfirst : p ∣ repunit t
  · have hdB : p ∣ 10 ^ t - 1 := by
      have he := repunit_formula t
      have : 10 ^ t - 1 = 9 * repunit t := by omega
      rw [this]
      exact dvd_mul_of_dvd_right hfirst _
    have hB : 10 ^ t ≡ 1 [MOD p] :=
      (Nat.modEq_sub (Nat.one_le_pow _ _ (by decide))).of_dvd hdB
    have hc : c ≡ 3 [MOD p] := by
      simpa [c, Nat.mul_comm 2 t, pow_mul] using ((Nat.ModEq.refl 1).add hB).add (hB.pow 2)
    have hcop : p.Coprime c := hp.coprime_iff_not_dvd.mpr (fun hpc =>
      hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp ((hc.dvd_iff dvd_rfl).1 hpc)))
    have hsmall := (hcop.pow_left e).dvd_of_dvd_mul_right hd
    have hle : a (p ^ e) ≤ repunit t := Nat.sInf_le
      (s := {m : ℕ | 0 < m ∧ p ^ e ∣ m ∧ binaryDigits m})
      ⟨repunit_pos (by omega), hsmall, repunit_binary _⟩
    exact hle.trans_lt (repunit_strict (by omega))
  · have hcop := hp.coprime_iff_not_dvd.mpr hfirst
    have hsmall := (hcop.pow_left e).dvd_of_dvd_mul_left hd
    have hle : a (p ^ e) ≤ c := Nat.sInf_le
      (s := {m : ℕ | 0 < m ∧ p ^ e ∣ m ∧ binaryDigits m})
      ⟨by dsimp [c]; positivity, hsmall, three_block_binary (by omega)⟩
    exact hle.trans_lt (three_block_lt ht)

theorem prime_power_no_tie {p e k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hk : 0 < k) :
    a (p ^ e) ≠ a (10 ^ k - 1) := by
  intro he
  have hd := (least_multiple_mem (n := p ^ e) (pow_pos hp.pos _)).2.1
  rw [he] at hd
  exact (ne_of_lt (prime_power_benchmark_divisor hp hp3 hk hd)) he

theorem prime_no_tie {p k : ℕ} (hp : p.Prime) (hk : 0 < k) : a p ≠ a (10 ^ k - 1) := by
  by_cases he : p = 3
  · exact ne_of_lt (record_for_small (by omega))
  · simpa using (prime_power_no_tie (e := 1) hp he hk)

theorem record_for_linear_range {n k : ℕ} (hn : n ≤ 9 * k) (hr : n < 10 ^ k - 1) :
    a n < a (10 ^ k - 1) := by
  rcases hn.lt_or_eq with h | he
  · exact record_for_small h
  have hk : 1 < k := by
    by_contra! h
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with hzero | hone
    · simp [hzero] at hr
    · have hne : n = 9 := by simpa [hone] using he
      simp [hone, hne] at hr
  obtain ⟨m, hm, hd, hb, hl⟩ := strict_small_multiple (n := n) (by omega)
  have hu : a n ≤ m := Nat.sInf_le
    (s := {m : ℕ | 0 < m ∧ n ∣ m ∧ binaryDigits m}) ⟨hm, hd, hb⟩
  rw [benchmark, ← he]
  exact hu.trans_lt hl

theorem three_power_dvd_repunit_iff {e l : ℕ} (hl : 0 < l) :
    3 ^ e ∣ repunit l ↔ 3 ^ e ∣ l := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h1 := repunit_formula l
  have h9 : 10 ^ l - 1 = 9 * repunit l := by omega
  have hpos := repunit_pos hl
  have hv := padicValNat.pow_sub_pow (p := 3) (x := 10) (y := 1) (by decide)
    (by decide) (by decide) (by decide) hl.ne'
  rw [one_pow, h9, padicValNat.mul (by decide) hpos.ne'] at hv
  rw [Nat.pow_dvd_iff_le_padicValNat (by decide : 3 ≠ 1) hpos.ne',
    Nat.pow_dvd_iff_le_padicValNat (by decide : 3 ≠ 1) hl.ne']
  change padicValNat 3 9 + padicValNat 3 (repunit l) =
    padicValNat 3 9 + padicValNat 3 l at hv
  rw [Nat.add_left_cancel hv]

theorem prime_power_no_tie_in_range {p e k : ℕ} (hp : p.Prime) (hr : p ^ e < 10 ^ k - 1) :
    a (p ^ e) ≠ a (10 ^ k - 1) := by
  have hk : 0 < k := by
    by_contra! h
    have he : k = 0 := by omega
    simp [he] at hr
  by_cases hp3 : p = 3
  · subst p
    intro he
    have hd := (least_multiple_mem (n := 3 ^ e) (by positivity)).2.1
    rw [he, benchmark] at hd
    have hl := (three_power_dvd_repunit_iff (by omega : 0 < 9 * k)).1 hd
    exact (record_for_linear_range (Nat.le_of_dvd (by omega) hl) hr).ne he
  · exact prime_power_no_tie hp hp3 hk

theorem record_for_prime_power_divisor {p e k : ℕ} (hp : p.Prime)
    (hr : p ^ e < 10 ^ k - 1) (hd : p ^ e ∣ a (10 ^ k - 1)) :
    a (p ^ e) < a (10 ^ k - 1) := by
  have hpos := Nat.zero_lt_of_lt hr
  have hm := least_multiple_mem hpos
  have hle : a (p ^ e) ≤ a (10 ^ k - 1) := Nat.sInf_le
    (s := {m : ℕ | 0 < m ∧ p ^ e ∣ m ∧ binaryDigits m}) ⟨hm.1, hd, hm.2.2⟩
  exact lt_of_le_of_ne hle (prime_power_no_tie_in_range hp hr)

private def masksTwo : List ℕ := [
    0, 1, 2, 7, 4, 2, 14, 9, 8, 511, 2, 3,
    28, 9, 18, 14, 16, 29, 1022, 25, 4, 21, 6, 53,
    56, 4, 18, 895, 36, 109, 14, 59, 32, 63, 58, 18,
    2044, 7, 50, 21, 8, 31, 42, 109, 12, 1022, 106, 19,
    112, 97, 4, 35, 36, 35, 1790, 6, 72, 25, 218, 223,
    28, 37, 118, 991, 64, 18, 126, 107, 116, 133, 18, 19,
    4088, 17, 14, 28, 100, 9, 42, 147, 16, 1021, 62, 43,
    84, 58, 218, 215, 24, 213, 1022, 9, 212, 131, 38, 50,
    224, 225, 194]

set_option maxHeartbeats 1000000 in
theorem record_at_two : ∀ n < 10 ^ 2 - 1, a n < a (10 ^ 2 - 1) := by
  have hcert : ∀ n : Fin 99, 0 < n.val →
      let m := decodeMask 17 masksTwo[n.val]!
      0 < m ∧ n.val ∣ m ∧ m < 111111111111111111 := by decide +kernel
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · exact record_zero 2 (by decide)
  let m := decodeMask 17 masksTwo[n]!
  obtain ⟨hm, hd, hl⟩ := hcert ⟨n, hn⟩ hp
  have hle : a n ≤ m := Nat.sInf_le
    (s := {m : ℕ | 0 < m ∧ n ∣ m ∧ binaryDigits m}) ⟨hm, hd, decode_binary _ _⟩
  have hbenchmark : a (10 ^ 2 - 1) = 111111111111111111 := by rw [benchmark_closed_form]; decide
  rw [hbenchmark]
  exact hle.trans_lt hl


end OeisA4290
