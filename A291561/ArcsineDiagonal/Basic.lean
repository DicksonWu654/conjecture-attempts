module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace A291561

open Nat PowerSeries

theorem sin_linear : coeff 1 (PowerSeries.sin ℚ) = 1 := by
  norm_num [PowerSeries.sin]

noncomputable def arcsineSeries : PowerSeries ℚ :=
  (PowerSeries.sin ℚ).substInvOfIsUnit (sin_linear.symm ▸ isUnit_one)

noncomputable def triangleSeries : PowerSeries (PowerSeries ℚ) :=
  arcsineSeries.subst (PowerSeries.X * PowerSeries.C (PowerSeries.sin ℚ))

noncomputable def triangle (row col : ℕ) : ℚ :=
  ((2 * row - 1)! : ℚ) *
    coeff (2 * row - 1) (coeff (2 * col - 1) triangleSeries)

noncomputable def diagonal (n : ℕ) : ℚ :=
  -triangle (n + 1) n

end A291561
