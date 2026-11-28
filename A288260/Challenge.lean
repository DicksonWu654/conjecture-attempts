module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Int.Basic

@[expose] public section

namespace A288260

abbrev Word := List Bool

def rewriteWord (pair one : Word) : Word → Word
  | [] => []
  | true :: rest => one ++ rewriteWord pair one rest
  | false :: rest =>
      if rest.headD true then
        false :: rewriteWord pair one rest
      else
        match rest with
        | [] => [false]
        | _ :: suffix => pair ++ rewriteWord pair one suffix
termination_by structural w => w

def first : Word → Word := rewriteWord [false, false, true, false] [true, false, false]

def second : Word → Word := rewriteWord [false, true, false, true] [false, true, false]

def seed : Word := [false, false]

def a : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | 2 => 8
  | 3 => 16
  | n + 4 => 2 * a (n + 3) + 2 * a (n + 1) - 3 * a n

theorem substitution_lengths (n : ℕ) :
    (((first^[n]) seed).length : ℤ) = a n ∧ (((second^[n]) seed).length : ℤ) = a n := by
  sorry

end A288260
