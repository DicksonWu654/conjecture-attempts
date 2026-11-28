module

public import SubstitutionLengths

@[expose] public section

namespace A288260

private theorem rewrite_append_one (pair one : Word) (w z : Word) :
    rewriteWord pair one (w ++ true :: z) =
      rewriteWord pair one w ++ rewriteWord pair one (true :: z) := by
  match w with
  | [] => rfl
  | [false] => rfl
  | true :: rest =>
      change one ++ rewriteWord pair one (rest ++ true :: z) =
        (one ++ rewriteWord pair one rest) ++ rewriteWord pair one (true :: z)
      simpa only [List.append_assoc] using
        congrArg (one ++ ·) (rewrite_append_one pair one rest z)
  | false :: false :: rest =>
      change pair ++ rewriteWord pair one (rest ++ true :: z) =
        (pair ++ rewriteWord pair one rest) ++ rewriteWord pair one (true :: z)
      simpa only [List.append_assoc] using
        congrArg (pair ++ ·) (rewrite_append_one pair one rest z)
  | false :: true :: rest =>
      change false :: rewriteWord pair one ((true :: rest) ++ true :: z) =
        false :: (rewriteWord pair one (true :: rest) ++ rewriteWord pair one (true :: z))
      exact congrArg (false :: ·) (rewrite_append_one pair one (true :: rest) z)
termination_by structural w

private def gap (zeros : ℕ) : Word := true :: List.replicate zeros false

private inductive FirstGap where
  | a | b | c | d

private inductive FirstLetter where
  | start
  | block (g : FirstGap)

private def firstWidth : FirstGap → ℕ
  | .a => 1
  | .b => 2
  | .c => 3
  | .d => 4

private def firstGapStep : FirstGap → List FirstGap
  | .a => [.c]
  | .b => [.d, .a]
  | .c => [.d, .b]
  | .d => [.d, .c, .a]

private def firstCode : FirstLetter → Word
  | .start => seed
  | .block g => gap (firstWidth g)

private def firstStep : FirstLetter → List FirstLetter
  | .start => [.start, .block .a]
  | .block g => (firstGapStep g).map .block

private def firstShape (gs : List FirstGap) : List FirstLetter :=
  .start :: gs.map .block

private theorem flatMap_blocks {α β : Type} (block : α → β) (step : α → List α)
    (letterStep : β → List β) (h : ∀ g, letterStep (block g) = (step g).map block)
    (gs : List α) : (gs.map block).flatMap letterStep = (gs.flatMap step).map block := by
  simp only [List.flatMap_map, List.map_flatMap, h]

private theorem first_step_shape (gs : List FirstGap) :
    (firstShape gs).flatMap firstStep = firstShape (.a :: gs.flatMap firstGapStep) := by
  change FirstLetter.start :: FirstLetter.block .a :: (gs.map FirstLetter.block).flatMap firstStep =
    FirstLetter.start :: FirstLetter.block .a :: (gs.flatMap firstGapStep).map FirstLetter.block
  rw [flatMap_blocks FirstLetter.block firstGapStep firstStep (fun _ => rfl)]

private theorem first_gap_correct (g : FirstGap) :
    first (gap (firstWidth g)) = ((firstGapStep g).map FirstLetter.block).flatMap firstCode := by
  cases g <;> rfl

private theorem first_blocks_correct (gs : List FirstGap) :
    first ((gs.map FirstLetter.block).flatMap firstCode) =
      ((gs.flatMap firstGapStep).map FirstLetter.block).flatMap firstCode := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      cases gs with
      | nil => simpa [firstCode] using first_gap_correct g
      | cons k gs =>
          have split := rewrite_append_one [false, false, true, false] [true, false, false]
            (gap (firstWidth g))
            (List.replicate (firstWidth k) false ++ (gs.map FirstLetter.block).flatMap firstCode)
          change first (gap (firstWidth g) ++ ((k :: gs).map FirstLetter.block).flatMap firstCode) =
            first (gap (firstWidth g)) ++ first (((k :: gs).map FirstLetter.block).flatMap firstCode) at split
          change first (gap (firstWidth g) ++ ((k :: gs).map FirstLetter.block).flatMap firstCode) = _
          rw [split, first_gap_correct, ih]
          simp only [List.flatMap_cons, List.map_append, List.flatMap_append]

private theorem first_step_correct (gs : List FirstGap) :
    first ((firstShape gs).flatMap firstCode) =
      ((firstShape gs).flatMap firstStep).flatMap firstCode := by
  rw [first_step_shape]
  change first (seed ++ (gs.map FirstLetter.block).flatMap firstCode) =
    first seed ++ ((gs.flatMap firstGapStep).map FirstLetter.block).flatMap firstCode
  rw [← first_blocks_correct]
  rfl

private inductive SecondGap where
  | a | b | c

private inductive SecondEnd where
  | x | y | z

private inductive SecondLetter where
  | start (two : Bool)
  | block (g : SecondGap)
  | finish (e : SecondEnd)

private def secondWidth : SecondGap → ℕ
  | .a => 1
  | .b => 2
  | .c => 3

private def secondEndWidth : SecondEnd → ℕ
  | .x => 0
  | .y => 1
  | .z => 2

private def secondCode : SecondLetter → Word
  | .start false => [false]
  | .start true => seed
  | .block g => gap (secondWidth g)
  | .finish e => gap (secondEndWidth e)

private def secondGapStep : SecondGap → List SecondGap
  | .a => [.c]
  | .b => [.b, .a, .a]
  | .c => [.b, .a, .b]

private def secondStartStep : Bool → Bool × List SecondGap
  | false => (true, [])
  | true => (false, [.a, .a])

private def secondEndStep : SecondEnd → List SecondGap × SecondEnd
  | .x => ([], .y)
  | .y => ([], .z)
  | .z => ([.b, .a], .x)

private def secondStep : SecondLetter → List SecondLetter
  | .start two => .start (secondStartStep two).1 :: (secondStartStep two).2.map .block
  | .block g => (secondGapStep g).map .block
  | .finish e => (secondEndStep e).1.map .block ++ [.finish (secondEndStep e).2]

private def secondBody (gs : List SecondGap) (e : SecondEnd) : List SecondLetter :=
  gs.map .block ++ [.finish e]

private def secondShape (two : Bool) (gs : List SecondGap) (e : SecondEnd) : List SecondLetter :=
  .start two :: secondBody gs e

private theorem second_step_shape (two : Bool) (gs : List SecondGap) (e : SecondEnd) :
    (secondShape two gs e).flatMap secondStep =
      secondShape (secondStartStep two).1
        ((secondStartStep two).2 ++ gs.flatMap secondGapStep ++ (secondEndStep e).1)
        (secondEndStep e).2 := by
  have blocks := flatMap_blocks SecondLetter.block secondGapStep secondStep (fun _ => rfl) gs
  simp [secondShape, secondBody, secondStep, List.map_append, List.append_assoc, blocks]

private theorem second_body_starts_one (gs : List SecondGap) (e : SecondEnd) :
    ∃ z, (secondBody gs e).flatMap secondCode = true :: z := by
  cases gs <;> exact ⟨_, rfl⟩

private theorem second_start_correct (two : Bool) :
    second (secondCode (.start two)) ++ [false] =
      (secondStep (.start two)).flatMap secondCode := by
  cases two <;> rfl

private theorem second_end_correct (e : SecondEnd) :
    second (secondCode (.finish e)) = false :: (secondStep (.finish e)).flatMap secondCode := by
  cases e <;> rfl

private theorem second_gap_correct (g : SecondGap) :
    second (secondCode (.block g)) ++ [false] =
      false :: (secondStep (.block g)).flatMap secondCode := by
  cases g <;> rfl

private theorem second_append_one (w z : Word) :
    second (w ++ true :: z) = second w ++ second (true :: z) :=
  rewrite_append_one _ _ w z

private theorem second_body_correct (gs : List SecondGap) (e : SecondEnd) :
    second ((secondBody gs e).flatMap secondCode) =
      false :: ((secondBody gs e).flatMap secondStep).flatMap secondCode := by
  induction gs with
  | nil => simpa [secondBody] using second_end_correct e
  | cons g gs ih =>
      obtain ⟨z, hz⟩ := second_body_starts_one gs e
      change second (secondCode (.block g) ++ (secondBody gs e).flatMap secondCode) =
        false :: ((secondStep (.block g) ++ (secondBody gs e).flatMap secondStep).flatMap secondCode)
      rw [hz, second_append_one, ← hz, ih, List.flatMap_append]
      change second (secondCode (.block g)) ++ ([false] ++ _) = _
      rw [← List.append_assoc, second_gap_correct]
      rfl

private theorem second_step_correct (two : Bool) (gs : List SecondGap) (e : SecondEnd) :
    second ((secondShape two gs e).flatMap secondCode) =
      ((secondShape two gs e).flatMap secondStep).flatMap secondCode := by
  obtain ⟨z, hz⟩ := second_body_starts_one gs e
  change second (secondCode (.start two) ++ (secondBody gs e).flatMap secondCode) =
    (secondStep (.start two) ++ (secondBody gs e).flatMap secondStep).flatMap secondCode
  rw [hz, second_append_one, ← hz, second_body_correct, List.flatMap_append]
  change second (secondCode (.start two)) ++ ([false] ++ _) = _
  rw [← List.append_assoc, second_start_correct]
  rfl

private theorem first_iterate_shape (n : ℕ) :
    ∃ gs, (List.flatMap firstStep)^[n] [.start] = firstShape gs := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
      obtain ⟨gs, h⟩ := ih
      rw [Function.iterate_succ_apply', h, first_step_shape]
      exact ⟨_, rfl⟩

private theorem second_iterate_shape (n : ℕ) :
    ∃ two gs e, (List.flatMap secondStep)^[n] (secondShape false [.a] .x) =
      secondShape two gs e := by
  induction n with
  | zero => exact ⟨false, [.a], .x, rfl⟩
  | succ n ih =>
      obtain ⟨two, gs, e, h⟩ := ih
      rw [Function.iterate_succ_apply', h, second_step_shape]
      exact ⟨_, _, _, rfl⟩

private theorem first_iterate_correct (n : ℕ) :
    (first^[n]) seed = ((List.flatMap firstStep)^[n] [.start]).flatMap firstCode := by
  induction n with
  | zero => rfl
  | succ n ih =>
      obtain ⟨gs, h⟩ := first_iterate_shape n
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h, first_step_correct]

private theorem second_iterate_correct (n : ℕ) :
    (second^[n + 1]) seed =
      ((List.flatMap secondStep)^[n] (secondShape false [.a] .x)).flatMap secondCode := by
  induction n with
  | zero => rfl
  | succ n ih =>
      obtain ⟨two, gs, e, h⟩ := second_iterate_shape n
      change (second^[(n + 1).succ]) seed = _
      rw [Function.iterate_succ_apply' second (n + 1),
        Function.iterate_succ_apply' (List.flatMap secondStep) n, ih, h, second_step_correct]

private def blockLength {α : Type} (code : α → Word) (step : α → List α)
    (n : ℕ) (w : List α) : ℤ := (((List.flatMap step)^[n] w).flatMap code).length

private theorem iterate_flatMap_append {α : Type} (step : α → List α) (n : ℕ) (u v : List α) :
    (List.flatMap step)^[n] (u ++ v) = (List.flatMap step)^[n] u ++ (List.flatMap step)^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, List.flatMap_append]

private theorem blockLength_append {α : Type} (code : α → Word) (step : α → List α)
    (n : ℕ) (u v : List α) :
    blockLength code step n (u ++ v) = blockLength code step n u + blockLength code step n v := by
  simp only [blockLength, iterate_flatMap_append, List.flatMap_append, List.length_append,
    Int.natCast_add]

private def recurs (f : ℕ → ℤ) (n : ℕ) : Prop :=
  f (n + 4) = 2 * f (n + 3) + 2 * f (n + 1) - 3 * f n

private theorem blocks_recur {α : Type} (code : α → Word) (step : α → List α)
    (localCheck : ∀ x, recurs (fun n => blockLength code step n [x]) 0)
    (w : List α) (n : ℕ) : recurs (fun k => blockLength code step k w) n := by
  have atZero (u : List α) : recurs (fun k => blockLength code step k u) 0 := by
    induction u with
    | nil => exact rfl
    | cons x u ih =>
        have hx := localCheck x
        simp only [recurs, Nat.zero_add] at hx ih ⊢
        change blockLength code step 4 ([x] ++ u) =
          2 * blockLength code step 3 ([x] ++ u) +
            2 * blockLength code step 1 ([x] ++ u) - 3 * blockLength code step 0 ([x] ++ u)
        simp only [blockLength_append]
        omega
  have h := atZero ((List.flatMap step)^[n] w)
  simp only [recurs, Nat.zero_add, blockLength] at h ⊢
  simpa only [Nat.add_comm n, Function.iterate_add_apply, Function.iterate_zero_apply] using h

private theorem first_local (x : FirstLetter) : recurs (fun n => blockLength firstCode firstStep n [x]) 0 := by
  cases x with
  | start => exact rfl
  | block g => cases g <;> exact rfl

private theorem second_local (x : SecondLetter) :
    recurs (fun n => blockLength secondCode secondStep n [x]) 0 := by
  cases x with
  | start two => cases two <;> exact rfl
  | block g => cases g <;> exact rfl
  | finish e => cases e <;> exact rfl

private def lengthAt (step : Word → Word) (n : ℕ) : ℤ := ((step^[n]) seed).length

private theorem first_recurrence (n : ℕ) : recurs (lengthAt first) n := by
  have h := blocks_recur firstCode firstStep first_local [.start] n
  simpa only [recurs, blockLength, lengthAt, first_iterate_correct] using h

private theorem second_recurrence (n : ℕ) : recurs (lengthAt second) n := by
  cases n with
  | zero => exact rfl
  | succ n =>
      have h := blocks_recur secondCode secondStep second_local (secondShape false [.a] .x) n
      change lengthAt second (n + 4 + 1) =
        2 * lengthAt second (n + 3 + 1) + 2 * lengthAt second (n + 1 + 1) -
          3 * lengthAt second (n + 1)
      simpa only [recurs, blockLength, lengthAt, second_iterate_correct] using h

private theorem eq_a (f : ℕ → ℤ) (h0 : f 0 = 2) (h1 : f 1 = 4) (h2 : f 2 = 8)
    (h3 : f 3 = 16) (hr : ∀ n, recurs f n) (n : ℕ) : f n = a n := by
  have window (k : ℕ) : f k = a k ∧ f (k + 1) = a (k + 1) ∧
      f (k + 2) = a (k + 2) ∧ f (k + 3) = a (k + 3) := by
    induction k with
    | zero => exact ⟨h0, h1, h2, h3⟩
    | succ k ih =>
        obtain ⟨e0, e1, e2, e3⟩ := ih
        refine ⟨e1, e2, e3, ?_⟩
        change f (k + 4) = a (k + 4)
        have h := hr k
        unfold recurs at h
        rw [h, a, e3, e1, e0]
  exact (window n).1

theorem substitution_lengths (n : ℕ) :
    (((first^[n]) seed).length : ℤ) = a n ∧ (((second^[n]) seed).length : ℤ) = a n :=
  ⟨eq_a (lengthAt first) rfl rfl rfl rfl first_recurrence n,
    eq_a (lengthAt second) rfl rfl rfl rfl second_recurrence n⟩


end A288260
