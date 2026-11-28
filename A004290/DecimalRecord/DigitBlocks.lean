module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Algebra.BigOperators.ModEq
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DecimalBlocks

open Finset

def binaryDigits (m : ℕ) : Prop :=
  ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1

def value (l : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range l, f i * 10 ^ i

def repunit (l : ℕ) : ℕ := ∑ i ∈ range l, 10 ^ i

theorem repunit_formula (l : ℕ) : 9 * repunit l + 1 = 10 ^ l := by
  simpa [repunit, Nat.mul_comm] using geom_sum_mul_add (9 : ℕ) l

theorem value_succ (l : ℕ) (f : ℕ → ℕ) :
    value (l + 1) f = f 0 + 10 * value l (fun i => f (i + 1)) := by
  rw [value, sum_range_succ', value, mul_sum]
  simp only [pow_zero, mul_one, pow_succ]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem binary_value {l : ℕ} {f : ℕ → ℕ} (hf : ∀ i < l, f i ≤ 1) :
    binaryDigits (value l f) := by
  induction l generalizing f with
  | zero => simp [binaryDigits, value]
  | succ l ih =>
    rw [value_succ]
    have hzero := hf 0 (by omega)
    have htail := ih (f := fun i => f (i + 1)) (fun i hi => hf _ (by omega))
    by_cases h : f 0 = 0 ∧ value l (fun i => f (i + 1)) = 0
    · simp [h.1, h.2, binaryDigits]
    intro d hd
    rw [Nat.digits_add 10 (by decide) _ _ (by omega) (by tauto)] at hd
    rcases List.mem_cons.mp hd with he | he
    · omega
    · exact htail d he

theorem exists_digits {m l : ℕ} (hm : m < 10 ^ l) :
    ∃ f : ℕ → ℕ, value l f = m ∧ ∀ i < l, f i < 10 ∧
      (binaryDigits m → f i ≤ 1) := by
  induction l generalizing m with
  | zero =>
    have : m = 0 := by simpa using hm
    exact ⟨fun _ => 0, by simp [value, this], by simp⟩
  | succ l ih =>
    have hdiv : m / 10 < 10 ^ l := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hm)
    obtain ⟨g, hg, hb⟩ := ih hdiv
    refine ⟨fun i => Nat.casesOn i (m % 10) g, ?_, ?_⟩
    · rw [value_succ]
      change m % 10 + 10 * value l g = m
      rw [hg, Nat.mod_add_div]
    · intro i hi
      by_cases hz : m = 0
      · subst m
        cases i with
        | zero => simp
        | succ j => exact hb j (by omega)
      have hm_digits := Nat.digits_def' (b := 10) (n := m) (by decide) (by omega)
      cases i with
      | zero =>
        refine ⟨Nat.mod_lt _ (by decide), fun h => ?_⟩
        have := h (m % 10) (by rw [hm_digits]; exact List.Mem.head _)
        change m % 10 ≤ 1
        omega
      | succ j =>
        have hj := hb j (by omega)
        refine ⟨hj.1, fun h => hj.2 (fun d hd => h d ?_)⟩
        rw [hm_digits]
        exact List.Mem.tail _ hd

theorem grid_sum (t k : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (t * k), f i = ∑ b ∈ range t, ∑ j ∈ range k, f (b * k + j) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

def folded (k l : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range l, f i * 10 ^ (i % k)

theorem fold_mod (k l : ℕ) (f : ℕ → ℕ) :
    value l f ≡ folded k l f [MOD 10 ^ k - 1] := by
  apply Nat.ModEq.sum
  intro i _
  apply Nat.ModEq.mul_left
  have h : 10 ^ k ≡ 1 [MOD 10 ^ k - 1] := Nat.modEq_sub (Nat.one_le_pow _ _ (by decide))
  conv_lhs => rw [← Nat.mod_add_div i k, pow_add, pow_mul]
  simpa using (h.pow (i / k)).mul_left (10 ^ (i % k))

theorem fold_ones (k t : ℕ) : folded k (t * k) (fun _ => 1) = t * repunit k := by
  rw [folded, grid_sum]
  have h (b : ℕ) : ∑ j ∈ range k, 1 * 10 ^ ((b * k + j) % k) = repunit k := by
    apply sum_congr rfl
    intro j hj
    simp [Nat.mod_eq_of_lt (mem_range.mp hj)]
  simp only [h, sum_const, card_range, nsmul_eq_mul, Nat.cast_id]


theorem weighted_strict {l : ℕ} {f g w : ℕ → ℕ} (h : ∀ i < l, f i ≤ g i)
    (hw : ∀ i < l, 0 < w i) :
    (∑ i ∈ range l, f i * w i) < ∑ i ∈ range l, g i * w i ↔
      ∃ i < l, f i < g i := by
  constructor
  · intro hlt
    by_contra! hn
    exact (not_le_of_gt hlt) (sum_le_sum (fun i hi => Nat.mul_le_mul_right _ (hn i (mem_range.mp hi))))
  · rintro ⟨i, hi, hi'⟩
    exact sum_lt_sum (fun j hj => Nat.mul_le_mul_right _ (h j (mem_range.mp hj)))
      ⟨i, mem_range.mpr hi, Nat.mul_lt_mul_of_pos_right hi' (hw i hi)⟩

theorem value_positive {l : ℕ} (f : ℕ → ℕ) :
    0 < value l f ↔ ∃ i < l, 0 < f i := by
  simpa [value] using weighted_strict (f := fun _ => 0) (g := f) (w := fun i => 10 ^ i)
    (l := l) (by simp) (by intros; positivity)

theorem fold_positive {k l : ℕ} (f : ℕ → ℕ) :
    0 < folded k l f ↔ ∃ i < l, 0 < f i := by
  simpa [folded] using weighted_strict (f := fun _ => 0) (g := f) (w := fun i => 10 ^ (i % k))
    (l := l) (by simp) (by intros; positivity)

theorem below_repunit {l : ℕ} {f : ℕ → ℕ} (hf : ∀ i < l, f i ≤ 1) :
    value l f < repunit l ↔ ∃ i < l, f i < 1 := by
  simpa [value, repunit] using weighted_strict (g := fun _ => 1) (w := fun i => 10 ^ i)
    hf (by intros; positivity)

theorem below_fold {k t : ℕ} {f : ℕ → ℕ} (hf : ∀ i < t * k, f i ≤ 1) :
    folded k (t * k) f < t * repunit k ↔ ∃ i < t * k, f i < 1 := by
  rw [← fold_ones]
  exact weighted_strict hf (by intros; positivity)

theorem benchmark_admissible (k : ℕ) :
    (10 ^ k - 1) ∣ repunit (9 * k) ∧ binaryDigits (repunit (9 * k)) := by
  have he : value (9 * k) (fun _ => 1) = repunit (9 * k) := by simp [value, repunit]
  rw [← he]
  refine ⟨?_, binary_value (by simp)⟩
  rw [(fold_mod k (9 * k) _).dvd_iff dvd_rfl, fold_ones]
  have := repunit_formula k
  have heq : 9 * repunit k = 10 ^ k - 1 := by omega
  rw [heq]

theorem benchmark_minimal {m k : ℕ} (hm : 0 < m) (hd : (10 ^ k - 1) ∣ m)
    (hb : binaryDigits m) : repunit (9 * k) ≤ m := by
  by_contra! h
  have hr := repunit_formula (9 * k)
  obtain ⟨f, he, hf⟩ := exists_digits (m := m) (l := 9 * k) (by omega)
  have hl := fun i (hi : i < 9 * k) => (hf i hi).2 hb
  rw [← he] at h hm hd
  have hp := (fold_positive (k := k) f).2 ((value_positive f).1 hm)
  have hlt := (below_fold (t := 9) hl).2 ((below_repunit hl).1 h)
  have dvd := ((fold_mod k _ f).dvd_iff dvd_rfl).1 hd
  have := Nat.le_of_dvd hp dvd
  have := repunit_formula k
  omega

theorem unfold_digits {k m : ℕ} (hm : m < 10 ^ k) :
    ∃ f : ℕ → ℕ, (∀ i < 9 * k, f i ≤ 1) ∧ folded k (9 * k) f = m := by
  obtain ⟨d, hd, hdec⟩ := exists_digits hm
  let f (i : ℕ) := if i / k < d (i % k) then 1 else 0
  refine ⟨f, fun i _ => by dsimp [f]; split <;> decide, ?_⟩
  rw [folded, grid_sum, sum_comm, ← hd]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have hk : 0 < k := by omega
  have hmod (b : ℕ) : (b * k + j) % k = j := by simp [Nat.mod_eq_of_lt hj']
  have hdiv (b : ℕ) : (b * k + j) / k = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hj', Nat.zero_add]
  simp only [f, hmod, hdiv, ← sum_mul]
  congr 1
  have hset : (range 9).filter (fun b => b < d j) = range (d j) := by
    ext b
    have := (hdec j hj').1
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, hset]
  simp


theorem repunit_pos {l : ℕ} (hl : 0 < l) : 0 < repunit l := by
  have h := (value_positive (l := l) (fun _ => 1)).2 ⟨0, hl, by decide⟩
  simpa [value, repunit] using h

theorem repunit_strict : StrictMono repunit := by
  apply strictMono_nat_of_lt_succ
  intro l
  simp [repunit, sum_range_succ]

theorem repunit_binary (l : ℕ) : binaryDigits (repunit l) := by
  simpa [repunit, value] using binary_value (l := l) (f := fun _ => 1) (by simp)

theorem ordered_collision {n : ℕ} (u : ℕ → ℕ) (hn : 0 < n) :
    ∃ i j : ℕ, i < j ∧ j ≤ n ∧ u i ≡ u j [MOD n] := by
  let f (i : Fin (n + 1)) : Fin n := ⟨u i % n, Nat.mod_lt _ hn⟩
  have h : ¬Function.Injective f := by
    intro hi
    have := Fintype.card_le_of_injective f hi
    simp at this
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i, j, he, hne⟩ := h
  have heq : u i ≡ u j [MOD n] := congrArg Fin.val he
  rcases lt_or_gt_of_ne hne with hij | hij
  · exact ⟨i, j, hij, Nat.le_of_lt_succ j.isLt, heq⟩
  · exact ⟨j, i, hij, Nat.le_of_lt_succ i.isLt, heq.symm⟩

theorem repunit_collision_multiple {n i j : ℕ} (hij : i < j) (he : repunit i ≡ repunit j [MOD n]) :
    ∃ m, 0 < m ∧ n ∣ m ∧ binaryDigits m ∧ m ≤ repunit j := by
  have hdiff := (Nat.modEq_iff_dvd' (repunit_strict.monotone hij.le)).1 he
  have hpos := repunit_pos (l := j - i) (by omega)
  have hsplit : repunit j = repunit i + 10 ^ i * repunit (j - i) := by
    conv_lhs => rw [← Nat.add_sub_of_le hij.le, repunit, sum_range_add]
    rw [repunit, repunit, mul_sum]
    simp [pow_add]
  refine ⟨repunit j - repunit i, Nat.sub_pos_of_lt (repunit_strict hij), hdiff, ?_,
    Nat.sub_le _ _⟩
  rw [hsplit, Nat.add_sub_cancel_left]
  intro d hd
  rw [Nat.digits_base_pow_mul (by decide) hpos] at hd
  rcases List.mem_append.mp hd with hz | hr
  · exact Or.inl (List.mem_replicate.mp hz).2
  · exact repunit_binary _ d hr

theorem small_multiple {n : ℕ} (hn : 0 < n) :
    ∃ m, 0 < m ∧ n ∣ m ∧ binaryDigits m ∧ m ≤ repunit n := by
  obtain ⟨i, j, hij, hj, he⟩ := ordered_collision repunit hn
  obtain ⟨m, hm, hd, hb, hle⟩ := repunit_collision_multiple hij he
  exact ⟨m, hm, hd, hb, hle.trans (repunit_strict.monotone hj)⟩

theorem strict_small_multiple {n : ℕ} (hn : 10 ≤ n) :
    ∃ m, 0 < m ∧ n ∣ m ∧ binaryDigits m ∧ m < repunit n := by
  let u (i : ℕ) := if i = n then 10 else repunit i
  obtain ⟨i, j, hij, hj, he⟩ := ordered_collision u (by omega : 0 < n)
  have hi : i < n := by omega
  by_cases hend : j = n
  · subst j
    simp [u, hi.ne] at he
    rcases i with _ | i
    · have hd : n ∣ 10 := Nat.modEq_zero_iff_dvd.mp (by simpa [repunit] using he.symm)
      have hle : 10 < repunit n := lt_of_lt_of_le (by decide : 10 < repunit 2)
        (repunit_strict.monotone (by omega))
      exact ⟨10, by decide, hd, by
        simpa [value, sum_range_succ] using binary_value (l := 2) (f := fun i => if i = 1 then 1 else 0) (by intro i _; split <;> decide), hle⟩
    rcases i with _ | i
    · have he' : 1 ≡ 10 [MOD n] := by simpa [repunit] using he
      have hd : n ∣ 9 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 10)).1 he'
      have := Nat.le_of_dvd (by decide : 0 < 9) hd
      omega
    let l := i + 2
    let f (j : ℕ) := if j = 1 then 0 else 1
    have hf (j : ℕ) : f j ≤ 1 := by dsimp [f]; split <;> decide
    have heq : value l f + 10 = repunit l := by
      have h1 : 1 ∈ range l := mem_range.mpr (by dsimp [l]; omega)
      have h10 : (∑ j ∈ range l, if j = 1 then 10 else 0) = (10 : ℕ) := by simp [h1]
      rw [← h10, value, ← sum_add_distrib, repunit]
      apply sum_congr rfl
      intro j _
      by_cases h : j = 1 <;> simp [f, h]
    have hmod : value l f + 10 ≡ 0 + 10 [MOD n] := by rw [heq]; exact he
    have hd := Nat.modEq_zero_iff_dvd.mp (hmod.add_right_cancel' 10)
    have hp : 0 < value l f := (value_positive f).2 ⟨0, by dsimp [l]; omega, by decide⟩
    exact ⟨_, hp, hd, binary_value (fun j _ => hf j),
      (by omega : value l f < repunit l).trans (repunit_strict hi)⟩
  · simp [u, hend, hi.ne] at he
    obtain ⟨m, hm, hd, hb, hle⟩ := repunit_collision_multiple hij he
    exact ⟨m, hm, hd, hb, hle.trans_lt (repunit_strict (by omega))⟩

def subsetResidues (n : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | l + 1 => subsetResidues n l ∪ (subsetResidues n l).image (fun r => (r + 10 ^ l) % n)

theorem mem_subsetResidues {n l r : ℕ} :
    r ∈ subsetResidues n l ↔
      ∃ f : ℕ → ℕ, (∀ i < l, f i ≤ 1) ∧ r = value l f % n := by
  induction l generalizing r with
  | zero => simp [subsetResidues, value]
  | succ l ih =>
    have append (f : ℕ → ℕ) : value (l + 1) f = value l f + f l * 10 ^ l := sum_range_succ _ _
    constructor
    · intro hr
      have liftDigit (f : ℕ → ℕ) (hf : ∀ i < l, f i ≤ 1) (d : ℕ) (hd : d ≤ 1) :
          ∃ g : ℕ → ℕ, (∀ i < l + 1, g i ≤ 1) ∧ value (l + 1) g = value l f + d * 10 ^ l := by
        let g (i : ℕ) := if i = l then d else f i
        refine ⟨g, fun i hi => ?_, ?_⟩
        · by_cases he : i = l
          · simpa [g, he] using hd
          · simpa [g, he] using hf i (by omega)
        · rw [append]
          have he : value l g = value l f := sum_congr rfl (fun i hi => by
            simp [g, Nat.ne_of_lt (mem_range.mp hi)])
          simp [he, g]
      rcases mem_union.mp hr with h | h
      · obtain ⟨f, hf, he⟩ := ih.mp h
        obtain ⟨g, hg, hv⟩ := liftDigit f hf 0 (by decide)
        exact ⟨g, hg, by simpa [hv] using he⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
        obtain ⟨f, hf, he⟩ := ih.mp hx
        obtain ⟨g, hg, hv⟩ := liftDigit f hf 1 (by decide)
        exact ⟨g, hg, by simp [hv, he]⟩
    · rintro ⟨f, hf, rfl⟩
      have hmem := ih.mpr ⟨f, fun i (hi : i < l) => hf i (by omega), rfl⟩
      have hb := hf l (by omega)
      by_cases he : f l = 0
      · apply mem_union_left
        simpa [append, he] using hmem
      · have ho : f l = 1 := by omega
        apply mem_union_right
        exact mem_image.mpr ⟨_, hmem, by simp [append, ho]⟩

def decodeMask : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, b => b % 2 + 10 * decodeMask l (b / 2)

theorem decode_binary (l b : ℕ) : binaryDigits (decodeMask l b) := by
  induction l generalizing b with
  | zero => simp [binaryDigits, decodeMask]
  | succ l ih =>
    by_cases hz : b % 2 = 0 ∧ decodeMask l (b / 2) = 0
    · simp [binaryDigits, decodeMask, hz.1, hz.2]
    intro d hd
    rw [decodeMask, Nat.digits_add 10 (by decide) _ _ (by omega) (by tauto)] at hd
    rcases List.mem_cons.mp hd with he | he
    · omega
    · exact ih _ d he

def bitDigit (d b : ℕ) := d / 2 ^ b % 2

theorem four_bits (d : ℕ) (hd : d < 10) :
    ∑ b ∈ range 4, bitDigit d b * 2 ^ b = d := by
  have h : ∀ u : Fin 10, ∑ b ∈ range 4, bitDigit u.val b * 2 ^ b = u.val := by decide
  exact h ⟨d, hd⟩

theorem encode_mod_two {n t m : ℕ} (ht : 0 < t) (hm : m < 10 ^ t)
    (h : 10 ^ t ≡ 2 [MOD n]) :
    ∃ f : ℕ → ℕ, (∀ i < 4 * t, f i ≤ 1) ∧ value (4 * t) f ≡ m [MOD n] ∧
      (0 < m → 0 < value (4 * t) f) := by
  obtain ⟨d, hd, hdec⟩ := exists_digits hm
  let f (i : ℕ) := bitDigit (d (i % t)) (i / t)
  have hf (i : ℕ) : f i ≤ 1 := by dsimp [f, bitDigit]; omega
  have coord (b j : ℕ) (hj : j < t) : f (b * t + j) = bitDigit (d j) b := by
    dsimp [f]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht]
    simp [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
  have hcolumns : ∑ b ∈ range 4, ∑ j ∈ range t, f (b * t + j) * (2 ^ b * 10 ^ j) = m := by
    rw [sum_comm, ← hd, value]
    apply sum_congr rfl
    intro j hj
    simp_rw [coord _ _ (mem_range.mp hj), ← Nat.mul_assoc]
    rw [← sum_mul, four_bits _ (hdec j (mem_range.mp hj)).1]
  have hcong : value (4 * t) f ≡ m [MOD n] := by
    rw [value, grid_sum, ← hcolumns]
    apply Nat.ModEq.sum
    intro b _
    apply Nat.ModEq.sum
    intro j _
    rw [pow_add, Nat.mul_comm b t, pow_mul]
    exact ((h.pow b).mul_right (10 ^ j)).mul_left _
  refine ⟨f, fun i _ => hf i, hcong, ?_⟩
  intro hmpos
  by_contra! hzero
  have hnone : ¬∃ i < 4 * t, 0 < f i := fun hpos => (not_lt_of_ge hzero) ((value_positive f).2 hpos)
  push Not at hnone
  have hz (b j : ℕ) (hb : b < 4) (hj : j < t) : f (b * t + j) = 0 := by
    have hrow : (b + 1) * t ≤ 4 * t := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hrow
    exact Nat.eq_zero_of_le_zero (hnone _ (by omega))
  have : ∑ b ∈ range 4, ∑ j ∈ range t, f (b * t + j) * (2 ^ b * 10 ^ j) = 0 := by
    apply sum_eq_zero
    intro b hb
    apply sum_eq_zero
    intro j hj
    rw [hz _ _ (mem_range.mp hb) (mem_range.mp hj), zero_mul]
  omega

theorem repunit_three_blocks (t : ℕ) :
    repunit (3 * t) = repunit t * (1 + 10 ^ t + 10 ^ (2 * t)) := by
  rw [repunit, grid_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, zero_mul, one_mul]
  simp_rw [pow_add, ← mul_sum]
  unfold repunit
  ring

theorem three_block_binary {t : ℕ} (ht : 0 < t) :
    binaryDigits (1 + 10 ^ t + 10 ^ (2 * t)) := by
  let f (i : ℕ) := if i % t = 0 then 1 else 0
  have hf (i : ℕ) : f i ≤ 1 := by dsimp [f]; split <;> decide
  have hv : value (3 * t) f = 1 + 10 ^ t + 10 ^ (2 * t) := by
    rw [value, grid_sum]
    have hcol (b : ℕ) : ∑ j ∈ range t, f (b * t + j) * 10 ^ (b * t + j) = 10 ^ (b * t) := by
      rw [sum_eq_single 0]
      · simp [f]
      · intro j hj hj0
        simp [f, Nat.mod_eq_of_lt (mem_range.mp hj), hj0]
      · simp [ht]
    simp only [hcol, sum_range_succ, range_zero, sum_empty, zero_mul, one_mul, pow_zero, zero_add]
  rw [← hv]
  exact binary_value (fun i _ => hf i)

theorem three_block_lt {t : ℕ} (ht : 2 ≤ t) :
    1 + 10 ^ t + 10 ^ (2 * t) < repunit (3 * t) := by
  rw [repunit_three_blocks]
  have h := repunit_strict.monotone ht
  have : repunit 2 = 11 := by decide
  rw [this] at h
  have hpos : 0 < 1 + 10 ^ t + 10 ^ (2 * t) := by positivity
  simpa using (Nat.mul_lt_mul_of_pos_right (by omega : 1 < repunit t) hpos)

end DecimalBlocks
