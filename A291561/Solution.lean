module

public import ArcsineDiagonal
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace A291561

open Nat PowerSeries

private theorem sin_constant : constantCoeff (PowerSeries.sin ℚ) = 0 := by
  simp [PowerSeries.sin]

theorem sin_subst_arcsine :
    (PowerSeries.sin ℚ).subst arcsineSeries = (PowerSeries.X : PowerSeries ℚ) :=
  subst_substInvOfIsUnit_right _ sin_constant _

private theorem arcsine_linear : coeff 1 arcsineSeries = 1 := by
  unfold arcsineSeries
  rw [coeff_one_substInvOfIsUnit]
  have h (u : ℚˣ) (hu : (u : ℚ) = 1) : ((u⁻¹ : ℚˣ) : ℚ) = 1 := by
    have : u = 1 := Units.ext hu
    simp [this]
  exact h _ (by simp [sin_linear])

private theorem derivative_sin :
    PowerSeries.derivative (R := ℚ) (PowerSeries.sin ℚ) = PowerSeries.cos ℚ := by
  ext j
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
  · have hd : (2 * m + 1) / 2 = m := by omega
    have he : (2 * m) / 2 = m := by omega
    simp [coeff_derivative, PowerSeries.sin, PowerSeries.cos, hd, he, Nat.factorial_succ]
    field_simp
  · have hj : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    simp [coeff_derivative, PowerSeries.sin, PowerSeries.cos, hj]

private theorem derivative_cos :
    PowerSeries.derivative (R := ℚ) (PowerSeries.cos ℚ) = -PowerSeries.sin ℚ := by
  ext j
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
  · simp [coeff_derivative, PowerSeries.sin, PowerSeries.cos]
  · have hj : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    have hd : (2 * m + 1) / 2 = m := by omega
    have he : (2 * (m + 1)) / 2 = m + 1 := by omega
    simp [coeff_derivative, PowerSeries.sin, PowerSeries.cos, hj, hd, he, pow_succ,
      show (2 * (m + 1))! = (2 * m + 1 + 1) * (2 * m + 1)! by
        rw [← Nat.factorial_succ, hj]]
    field_simp
    ring

private theorem arcsine_ode :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) *
        PowerSeries.derivative (R := ℚ) (PowerSeries.derivative (R := ℚ) arcsineSeries) =
      PowerSeries.X * PowerSeries.derivative (R := ℚ) arcsineSeries := by
  let D := PowerSeries.derivative (R := ℚ)
  let c := (PowerSeries.cos ℚ).subst arcsineSeries
  have ha : HasSubst arcsineSeries :=
    HasSubst.substInvOfIsUnit _ _
  have hc : D c = -(PowerSeries.X : PowerSeries ℚ) * D arcsineSeries := by
    change D ((PowerSeries.cos ℚ).subst arcsineSeries) = _
    rw [derivative_subst ha, derivative_cos,
      ← coe_substAlgHom ha, map_neg, coe_substAlgHom ha, sin_subst_arcsine]
  have hprod : c * D arcsineSeries = 1 := by
    have h := congrArg D sin_subst_arcsine
    rwa [derivative_subst ha, derivative_sin, derivative_X] at h
  have hsq : c ^ 2 = 1 - (PowerSeries.X : PowerSeries ℚ) ^ 2 := by
    apply derivative.ext
    · change D (c ^ 2) = D (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2)
      rw [derivative_pow, map_sub, derivative_one, derivative_pow, derivative_X,
        pow_one, pow_one, hc]
      calc
        _ = -(2 * PowerSeries.X * (c * D arcsineSeries)) := by ring
        _ = _ := by rw [hprod]; ring
    · have hzero : constantCoeff arcsineSeries = 0 := by simp [arcsineSeries]
      rw [map_pow]
      change (constantCoeff ((PowerSeries.cos ℚ).subst arcsineSeries)) ^ 2 = _
      have hconst : constantCoeff ((PowerSeries.cos ℚ).subst arcsineSeries) = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_subst' ha, finsum_eq_single _ 0]
        · norm_num [PowerSeries.cos]
        · intro j hj
          simp [hzero, zero_pow hj]
      simp [hconst]
  have hderiv := congrArg D hprod
  rw [Derivation.leibniz, derivative_one, smul_eq_mul, smul_eq_mul, hc] at hderiv
  rw [← hsq]
  change c ^ 2 * D (D arcsineSeries) = PowerSeries.X * D arcsineSeries
  calc
    _ = c * (c * D (D arcsineSeries) + D arcsineSeries *
          (-(PowerSeries.X : PowerSeries ℚ) * D arcsineSeries)) +
          PowerSeries.X * D arcsineSeries * (c * D arcsineSeries) := by ring
    _ = _ := by rw [hderiv, hprod]; simp

theorem sin_subst_triangle :
    (PowerSeries.sin ℚ).subst triangleSeries =
      PowerSeries.X * PowerSeries.C (PowerSeries.sin ℚ) := by
  have ha : HasSubst arcsineSeries := HasSubst.substInvOfIsUnit _ _
  have hb : HasSubst (PowerSeries.X * PowerSeries.C (PowerSeries.sin ℚ)) :=
    .of_constantCoeff_zero' (by simp)
  unfold triangleSeries
  rw [← subst_comp_subst_apply ha hb, sin_subst_arcsine, subst_X hb]

private theorem coeff_triangleSeries (k : ℕ) :
    coeff k triangleSeries = coeff k arcsineSeries • (PowerSeries.sin ℚ) ^ k := by
  let s := PowerSeries.sin ℚ
  have h : HasSubst (PowerSeries.X * PowerSeries.C s) :=
    .of_constantCoeff_zero' (by simp)
  unfold triangleSeries
  change coeff k (arcsineSeries.subst (PowerSeries.X * PowerSeries.C s)) = _
  rw [coeff_subst' h, finsum_eq_single _ k]
  · rw [mul_pow, ← map_pow, mul_comm, coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro j hj
    rw [mul_pow, ← map_pow, mul_comm, coeff_C_mul_X_pow, ite_eq_right (Ne.symm hj), smul_zero]

private theorem coeff_two_pow (p : PowerSeries ℚ) (h0 : constantCoeff p = 1)
    (h1 : coeff 1 p = 0) (m : ℕ) :
    coeff 2 (p ^ m) = (m : ℚ) * coeff 2 p := by
  induction m with
  | zero => simp [coeff_one]
  | succ m ih =>
    have hp : coeff 0 p = 1 := by simpa using h0
    have hpow : coeff 0 (p ^ m) = 1 := by
      simp [h0]
    rw [pow_succ, coeff_mul]
    simp [show (2 : ℕ) = 1 + 1 by decide, Finset.Nat.sum_antidiagonal_succ, hp, hpow, h1, ih]
    ring

theorem coeff_sin_pow_add_two (m : ℕ) :
    coeff (m + 2) ((PowerSeries.sin ℚ) ^ m) = -(m : ℚ) / 6 := by
  let p : PowerSeries ℚ := PowerSeries.mk fun j => coeff (j + 1) (PowerSeries.sin ℚ)
  have hsin : PowerSeries.sin ℚ = PowerSeries.X * p := by
    ext j
    cases j with
    | zero => simp [PowerSeries.sin]
    | succ j => simp [p]
  have h0 : constantCoeff p = 1 := by norm_num [p, PowerSeries.sin, Nat.factorial_succ]
  have h1 : coeff 1 p = 0 := by norm_num [p, PowerSeries.sin]
  have h2 : coeff 2 p = -(1 : ℚ) / 6 := by
    have h : ¬ Even (3 : ℕ) := by decide
    norm_num [p, PowerSeries.sin, Nat.factorial_succ, h]
  rw [hsin, mul_pow, show m + 2 = 2 + m by omega, coeff_X_pow_mul,
    coeff_two_pow p h0 h1, h2]
  ring

private theorem arcsine_coeff_add_two (k : ℕ) (hk : 1 ≤ k) :
    coeff (k + 2) arcsineSeries =
      (k : ℚ)^2 * coeff k arcsineSeries / (((k : ℚ) + 2) * ((k : ℚ) + 1)) := by
  have hright :
      coeff k (PowerSeries.X * PowerSeries.derivative (R := ℚ) arcsineSeries) =
        coeff k arcsineSeries * (k : ℚ) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [coeff_succ_X_mul, coeff_derivative]
    simp
  have h := congrArg (coeff k) arcsine_ode
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', hright,
    coeff_derivative, coeff_derivative] at h
  apply (eq_div_iff (by positivity)).2
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  cases j with
  | zero =>
    norm_num at h ⊢
    linarith
  | succ j =>
    change _ - (if 2 ≤ j + 2 then coeff (j + 2 - 2)
      (PowerSeries.derivative (R := ℚ) (PowerSeries.derivative (R := ℚ) arcsineSeries)) else 0) = _ at h
    rw [ite_eq_left (by omega), Nat.add_sub_cancel, coeff_derivative, coeff_derivative] at h
    push_cast at h ⊢
    linear_combination h

private theorem coeff_arcsine_odd (m : ℕ) :
    coeff (2 * m + 1) arcsineSeries =
      ((2 * m)! : ℚ) / (4 ^ m * (m ! : ℚ) ^ 2 * ((2 * m + 1 : ℕ) : ℚ)) := by
  induction m with
  | zero => simpa using arcsine_linear
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
      arcsine_coeff_add_two _ (by omega), ih,
      show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m),
      Nat.factorial_succ m, pow_succ (4 : ℚ)]
    push_cast
    field_simp
    ring

theorem factorial_formula (n : ℕ) (hn : 1 ≤ n) :
    diagonal n =
      (n : ℚ) * ((2 * n - 2)! : ℚ) * ((2 * n + 2)! : ℚ) /
        (3 * 4 ^ n * ((n - 1)! : ℚ) * ((n + 1)! : ℚ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  unfold diagonal triangle
  rw [show 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 2 by omega,
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega, coeff_triangleSeries,
    PowerSeries.coeff_smul, smul_eq_mul, coeff_sin_pow_add_two, coeff_arcsine_odd,
    show 2 * (m + 1) - 2 = 2 * m by omega,
    show 2 * (m + 1) + 2 = ((2 * m + 1) + 2) + 1 by omega,
    show m.succ - 1 = m by rfl, show m.succ + 1 = (m + 1) + 1 by rfl,
    Nat.factorial_succ (2 * m + 1 + 2), pow_succ (4 : ℚ) m,
    Nat.factorial_succ (m + 1), Nat.factorial_succ m]
  push_cast
  field_simp
  ring

private theorem gamma_nat_add_half_factorial (m : ℕ) :
    Real.Gamma ((m : ℝ) + 1 / 2) =
      ((2 * m)! : ℝ) * Real.sqrt Real.pi / (4 ^ m * (m ! : ℝ)) := by
  induction m with
  | zero =>
    simpa only [Nat.cast_zero, zero_add, mul_zero, Nat.factorial_zero, Nat.cast_one,
      pow_zero, one_mul, div_one] using Real.Gamma_one_half_eq
  | succ m ih =>
    push_cast
    rw [show (m : ℝ) + 1 + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 by ring,
      Real.Gamma_add_one (by positivity), ih,
      show 2 * m.succ = (2 * m + 1) + 1 by omega,
      Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m),
      Nat.factorial_succ m, pow_succ (4 : ℝ)]
    push_cast
    field_simp
    ring

theorem scheuerle_formula (n : ℕ) (hn : 1 ≤ n) :
    (diagonal n : ℝ) =
      4 ^ n * Real.Gamma ((n : ℝ) - 1 / 2) * Real.Gamma ((n : ℝ) + 3 / 2) * (n : ℝ) /
        (3 * Real.pi) := by
  rw [factorial_formula n hn]
  push_cast
  have ha : (n : ℝ) - 1 / 2 = ((n - 1 : ℕ) : ℝ) + 1 / 2 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  have hb : (n : ℝ) + 3 / 2 = ((n + 1 : ℕ) : ℝ) + 1 / 2 := by
    push_cast
    ring
  rw [ha, hb, gamma_nat_add_half_factorial, gamma_nat_add_half_factorial,
    show 2 * (n - 1) = 2 * n - 2 by omega, show 2 * (n + 1) = 2 * n + 2 by omega]
  have hpow : (4 : ℝ) ^ (n - 1) * 4 ^ (n + 1) = 4 ^ n * 4 ^ n := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  let a : ℝ := (4 : ℝ) ^ (n - 1)
  let b : ℝ := (4 : ℝ) ^ (n + 1)
  let c : ℝ := (4 : ℝ) ^ n
  have hp : a * b = c * c := hpow
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hc_pos : 0 < c := by dsimp [c]; positivity
  change
    (n : ℝ) * ((2 * n - 2)! : ℝ) * ((2 * n + 2)! : ℝ) /
        (3 * c * ((n - 1)! : ℝ) * ((n + 1)! : ℝ)) =
      c * (((2 * n - 2)! : ℝ) * Real.sqrt Real.pi / (a * ((n - 1)! : ℝ))) *
        (((2 * n + 2)! : ℝ) * Real.sqrt Real.pi / (b * ((n + 1)! : ℝ))) *
        (n : ℝ) / (3 * Real.pi)
  field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos, ne_of_gt hc_pos, Real.pi_ne_zero]
  linear_combination Real.pi * hp + (c * c) * (Real.sq_sqrt Real.pi_pos.le).symm

end A291561
