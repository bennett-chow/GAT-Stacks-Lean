/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic

/-! A lifted circle of radius R with vertical displacement 2 π a per turn.
The quotient by translation in the last coordinate is a local isometry. -/
noncomputable section

namespace RicciFlow.Poincare.CircularRamp

open Set
open scoped RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)

def lift (R a θ : ℝ) : Space :=
  WithLp.toLp 2 ![R * Real.cos θ, R * Real.sin θ, a * θ]

def tangent (R a θ : ℝ) : Space :=
  WithLp.toLp 2 ![-R * Real.sin θ, R * Real.cos θ, a]

def acceleration (R θ : ℝ) : Space :=
  WithLp.toLp 2 ![-R * Real.cos θ, -R * Real.sin θ, 0]

private theorem coords {f : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {θ : ℝ}
    (h : ∀ i, HasDerivAt (fun x => f x i) (v i) θ) :
    HasDerivAt (fun x => (WithLp.toLp 2 (f x) : Space)) (WithLp.toLp 2 v) θ := by
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_pi.mpr h)

-- BEGIN READER lift_derivatives
theorem lift_derivatives (R a θ : ℝ) :
    HasDerivAt (lift R a) (tangent R a θ) θ ∧
      HasDerivAt (tangent R a) (acceleration R θ) θ := by
  constructor
  · apply coords
    intro i
    fin_cases i
    · simpa [neg_mul, mul_neg] using (Real.hasDerivAt_cos θ).const_mul R
    · exact (Real.hasDerivAt_sin θ).const_mul R
    · simpa using (hasDerivAt_id θ).const_mul a
  · apply coords
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_sin θ).const_mul (-R)
    · simpa [neg_mul, mul_neg] using (Real.hasDerivAt_cos θ).const_mul R
    · exact hasDerivAt_const θ a
-- END READER lift_derivatives

-- BEGIN READER speed_and_acceleration
theorem speed_and_acceleration (R a θ : ℝ) :
    ‖tangent R a θ‖ ^ 2 = R ^ 2 + a ^ 2 ∧
    ‖acceleration R θ‖ ^ 2 = R ^ 2 ∧
    inner ℝ (tangent R a θ) (acceleration R θ) = 0 := by
  simp only [tangent, acceleration, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply,
    Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Real.inner_apply]
  constructor
  · linear_combination R ^ 2 * Real.sin_sq_add_cos_sq θ
  constructor
  · linear_combination R ^ 2 * Real.sin_sq_add_cos_sq θ
  · ring
-- END READER speed_and_acceleration

/-- Time elapsed when the radius falls from R₀ to R₀ exp(-z). -/
def elapsed (R₀ a z : ℝ) : ℝ := R₀ ^ 2 * (1 - Real.exp (-2 * z)) / 2 + a ^ 2 * z

-- BEGIN READER elapsed_derivative
theorem elapsed_derivative (R₀ a z : ℝ) :
    HasDerivAt (elapsed R₀ a) ((R₀ * Real.exp (-z)) ^ 2 + a ^ 2) z := by
  have he := (Real.hasDerivAt_exp _).comp z ((hasDerivAt_id z).const_mul (-2))
  have h := (he.const_sub 1).const_mul (R₀ ^ 2)
  convert (h.div_const 2).add ((hasDerivAt_id z).const_mul (a ^ 2)) using 1
  · rfl
  · simp only [id_eq]
    rw [show -2 * z = (-z) + (-z) by ring, Real.exp_add]
    ring
-- END READER elapsed_derivative

private theorem elapsed_strictMono (R₀ : ℝ) {a : ℝ} (ha : 0 < a) :
    StrictMono (elapsed R₀ a) := by
  apply strictMono_of_deriv_pos
  intro z
  rw [(elapsed_derivative R₀ a z).deriv]
  positivity

private theorem elapsed_surjective (R₀ : ℝ) {a : ℝ} (ha : 0 < a) :
    Function.Surjective (elapsed R₀ a) := by
  intro t
  have hp : 0 < a ^ 2 := sq_pos_of_pos ha
  let b := t / a ^ 2
  have hb : a ^ 2 * b = t := by dsimp [b]; field_simp
  have hc : Continuous (elapsed R₀ a) :=
    continuous_iff_continuousAt.mpr fun z => (elapsed_derivative R₀ a z).continuousAt
  rcases le_total 0 t with ht | ht
  · have hb₀ : 0 ≤ b := div_nonneg ht hp.le
    have hexp : Real.exp (-2 * b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hterm : 0 ≤ R₀ ^ 2 * (1 - Real.exp (-2 * b)) / 2 := by positivity
    have hend : t ≤ elapsed R₀ a b := by unfold elapsed; rw [hb]; linarith
    obtain ⟨z, _, hzt⟩ := intermediate_value_Icc hb₀ hc.continuousOn
      ⟨by simpa [elapsed] using ht, hend⟩
    exact ⟨z, hzt⟩
  · have hb₀ : b ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hp.le
    have hexp : 1 ≤ Real.exp (-2 * b) := Real.one_le_exp_iff.mpr (by linarith)
    have hterm : R₀ ^ 2 * (1 - Real.exp (-2 * b)) / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (sq_nonneg _) (by linarith)) (by norm_num)
    have hend : elapsed R₀ a b ≤ t := by unfold elapsed; rw [hb]; linarith
    obtain ⟨z, _, hzt⟩ := intermediate_value_Icc hb₀ hc.continuousOn
      ⟨hend, by simpa [elapsed] using ht⟩
    exact ⟨z, hzt⟩

/-- The elapsed-time function as an increasing bijection. -/
def clock (R₀ a : ℝ) (ha : 0 < a) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (elapsed R₀ a)
    (elapsed_strictMono R₀ ha) (elapsed_surjective R₀ ha)

def radius (R₀ a : ℝ) (ha : 0 < a) (t : ℝ) : ℝ :=
  R₀ * Real.exp (-(clock R₀ a ha).symm t)

-- BEGIN READER unique_radius_at_time
theorem unique_radius_at_time (R₀ : ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    ∃! z : ℝ, 0 ≤ z ∧ elapsed R₀ a z = t := by
  let e := clock R₀ a ha
  have hz : elapsed R₀ a (e.symm t) = t := e.apply_symm_apply t
  have he : elapsed R₀ a 0 = 0 := by simp [elapsed]
  have hpos : 0 ≤ e.symm t := (elapsed_strictMono R₀ ha).le_iff_le.mp (by simpa [he, hz] using ht)
  refine ⟨e.symm t, ⟨hpos, hz⟩, ?_⟩
  exact fun y hy => (elapsed_strictMono R₀ ha).injective (hy.2.trans hz.symm)
-- END READER unique_radius_at_time

-- BEGIN READER radius_solution
theorem radius_solution {R₀ a : ℝ} (hR : 0 < R₀) (ha : 0 < a) (t : ℝ) :
    radius R₀ a ha 0 = R₀ ∧ 0 < radius R₀ a ha t ∧
      HasDerivAt (radius R₀ a ha)
        (-(radius R₀ a ha t) / ((radius R₀ a ha t) ^ 2 + a ^ 2)) t := by
  let e := clock R₀ a ha
  have he₀ : e 0 = 0 := by change elapsed R₀ a 0 = 0; simp [elapsed]
  have hz₀ : e.symm 0 = 0 := e.injective ((e.apply_symm_apply 0).trans he₀.symm)
  have hpos : 0 < (R₀ * Real.exp (-(e.symm t))) ^ 2 + a ^ 2 := by positivity
  have hInv := (elapsed_derivative R₀ a (e.symm t)).of_local_left_inverse
    e.symm.continuous.continuousAt hpos.ne'
    (Filter.Eventually.of_forall fun y => (e.apply_symm_apply y : elapsed R₀ a (e.symm y) = y))
  refine ⟨?_, mul_pos hR (Real.exp_pos _), ?_⟩
  · change R₀ * Real.exp (-(e.symm 0)) = R₀
    simp [hz₀]
  · convert ((Real.hasDerivAt_exp _).comp t hInv.neg).const_mul R₀ using 1 <;>
      first | rfl | simp [radius, e, div_eq_mul_inv, mul_assoc]
-- END READER radius_solution

-- BEGIN READER curvature_maximum
theorem curvature_maximum {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    R / (R ^ 2 + a ^ 2) ≤ 1 / (2 * a) ∧
      (R / (R ^ 2 + a ^ 2) = 1 / (2 * a) ↔ R = a) := by
  have hden : 0 < R ^ 2 + a ^ 2 := by positivity
  have htwo : 0 < 2 * a := by positivity
  constructor
  · rw [div_le_div_iff₀ hden htwo]
    nlinarith [sq_nonneg (R-a)]
  · rw [div_eq_div_iff hden.ne' htwo.ne']
    constructor
    · intro h
      nlinarith [sq_nonneg (R-a), sq_eq_zero_iff.mp (show (R-a)^2=0 by nlinarith)]
    · rintro rfl
      ring
-- END READER curvature_maximum

end RicciFlow.Poincare.CircularRamp

#check @RicciFlow.Poincare.CircularRamp.lift_derivatives
#print axioms RicciFlow.Poincare.CircularRamp.lift_derivatives
#check @RicciFlow.Poincare.CircularRamp.speed_and_acceleration
#print axioms RicciFlow.Poincare.CircularRamp.speed_and_acceleration
#check @RicciFlow.Poincare.CircularRamp.elapsed_derivative
#print axioms RicciFlow.Poincare.CircularRamp.elapsed_derivative
#check @RicciFlow.Poincare.CircularRamp.unique_radius_at_time
#print axioms RicciFlow.Poincare.CircularRamp.unique_radius_at_time
#check @RicciFlow.Poincare.CircularRamp.radius_solution
#print axioms RicciFlow.Poincare.CircularRamp.radius_solution
#check @RicciFlow.Poincare.CircularRamp.curvature_maximum
#print axioms RicciFlow.Poincare.CircularRamp.curvature_maximum
