/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic

/-! # A long meridian bounding a thin annulus

The developed rim runs once along the circumference of a Euclidean
cylinder, rises by twice its amplitude, then falls again. Its genuine
speed integral bounds its length from below. The parametrized annulus
to a straight circle has area independent of the derivative of the rim.
-/

set_option autoImplicit false
noncomputable section
open Real Set Topology MeasureTheory
namespace RicciFlow.Geometrization.FreeRimAnnulus

def rimHeight (a u : ℝ) : ℝ := a * (1 - cos (2 * π * u))

-- BEGIN READER height_periodic
theorem height_periodic (a : ℝ) : Function.Periodic (rimHeight a) 1 := by
  intro u
  simp [rimHeight, mul_add, Real.cos_add_two_pi]
-- END READER height_periodic

abbrev Angle := AddCircle (1 : ℝ)

/-- The complete period defines the height on the actual angle circle. -/
def circleHeight (a : ℝ) : Angle → ℝ := (height_periodic a).lift

/-- The winding-one graph is an embedding into the cylinder. Its image
remains embedded on any rectangular torus after reducing height modulo
an arbitrary positive transverse period. -/
-- BEGIN READER embedded_meridian
theorem embedded_meridian (a d : ℝ) :
    IsEmbedding (fun u : Angle => (u, circleHeight a u)) ∧
    IsEmbedding (fun u : Angle => (u, (circleHeight a u : AddCircle d))) := by
  have hc : Continuous (circleHeight a) := by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr
    change Continuous (rimHeight a)
    unfold rimHeight
    fun_prop
  constructor
  · exact Function.LeftInverse.isEmbedding (f := Prod.fst) (fun _ => rfl)
      continuous_fst (continuous_id.prodMk hc)
  · exact Function.LeftInverse.isEmbedding (f := Prod.fst) (fun _ => rfl)
      continuous_fst (continuous_id.prodMk ((AddCircle.continuous_mk' d).comp hc))
-- END READER embedded_meridian

def slope (a u : ℝ) : ℝ := a * (2 * π) * sin (2 * π * u)

/-- The actual height derivative on the developed cylinder. -/
-- BEGIN READER height_derivative
theorem height_derivative (a u : ℝ) : HasDerivAt (rimHeight a) (slope a u) u := by
  unfold rimHeight slope
  convert (((Real.hasDerivAt_cos _).comp u
    ((hasDerivAt_id u).const_mul (2 * π))).const_sub 1).const_mul a using 1
  all_goals simp only [Function.comp_def, id_eq]
  ring
-- END READER height_derivative

def developedRim (l a u : ℝ) : ℂ :=
  (l * u : ℝ) + (rimHeight a u : ℂ) * Complex.I

def developedVelocity (l a u : ℝ) : ℂ := (l : ℂ) + (slope a u : ℂ) * Complex.I

/-- Differentiating the developed plane curve gives horizontal velocity
equal to the circumference and imaginary velocity equal to the slope. -/
-- BEGIN READER rim_derivative
theorem rim_derivative (l a u : ℝ) :
    HasDerivAt (developedRim l a) (developedVelocity l a u) u := by
  unfold developedRim developedVelocity
  simpa [Pi.add_def] using (((hasDerivAt_id u).const_mul l).ofReal_comp.add
    ((height_derivative a u).ofReal_comp.mul_const Complex.I))
-- END READER rim_derivative

/-- The speed integral of the actual developed curve is at least 4a.
The two halves respectively rise and fall by 2a. -/
-- BEGIN READER wavy_rim_length
theorem wavy_rim_length (l a : ℝ) :
    4 * a ≤ ∫ u in (0 : ℝ)..1, ‖developedVelocity l a u‖ := by
  have hs : Continuous (slope a) := by unfold slope; fun_prop
  have hv : Continuous (fun u => ‖developedVelocity l a u‖) := by
    unfold developedVelocity slope
    fun_prop
  have h₁ := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1/2)
    (hs.intervalIntegrable _ _) (hv.intervalIntegrable _ _)
    (fun u _ => show slope a u ≤ ‖developedVelocity l a u‖ by
      simpa [developedVelocity] using Complex.im_le_norm (developedVelocity l a u))
  have h₂ := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1/2 : ℝ) ≤ 1)
    (hs.neg.intervalIntegrable _ _) (hv.intervalIntegrable _ _)
    (fun u _ => show -slope a u ≤ ‖developedVelocity l a u‖ by
      have him : (developedVelocity l a u).im = slope a u := by simp [developedVelocity]
      rw [← him]
      exact (neg_le_abs _).trans (Complex.abs_im_le_norm _))
  have ft (x y : ℝ) := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := x) (b := y) (fun u _ => height_derivative a u) (hs.intervalIntegrable _ _)
  change (∫ u in (1/2 : ℝ)..1, -slope a u) ≤ ∫ u in (1/2 : ℝ)..1, ‖developedVelocity l a u‖ at h₂
  rw [intervalIntegral.integral_neg, ft] at h₂
  rw [ft] at h₁
  have hm : rimHeight a (1/2) = 2*a := by
    unfold rimHeight
    rw [show 2 * π * (1 / 2) = π by ring, Real.cos_pi]
    ring
  have hz : rimHeight a 0 = 0 := by simp [rimHeight]
  have he : rimHeight a 1 = 0 := by simp [rimHeight]
  rw [hm, hz] at h₁
  rw [he, hm] at h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hv.intervalIntegrable 0 (1/2)) (hv.intervalIntegrable (1/2) 1)]
  linarith
-- END READER wavy_rim_length

def annulusChart (l a η u t : ℝ) : ℂ :=
  (l*u : ℝ) + ((-η+t*(rimHeight a u+η) : ℝ) : ℂ)*Complex.I

/-- The two tangent vectors for the actual ruled parametrization, each
computed by differentiating in its own direction before taking area. -/
-- BEGIN READER annulus_tangents
theorem annulus_tangents (l a η u t : ℝ) :
    HasDerivAt (fun v : ℝ => annulusChart l a η v t)
      ((l : ℂ)+((t*slope a u : ℝ) : ℂ)*Complex.I) u ∧
    HasDerivAt (fun v : ℝ => annulusChart l a η u v)
      (((rimHeight a u+η : ℝ) : ℂ)*Complex.I) t := by
  constructor
  · unfold annulusChart
    have hh := ((((height_derivative a u).add_const η).const_mul t).const_add (-η)).ofReal_comp
    simpa [Pi.add_def] using
      (((hasDerivAt_id u).const_mul l).ofReal_comp.add (hh.mul_const Complex.I))
  · unfold annulusChart
    have hh := (((hasDerivAt_id t).mul_const (rimHeight a u+η)).const_add (-η)).ofReal_comp
    simpa using (hh.mul_const Complex.I).const_add ((l*u : ℝ) : ℂ)
-- END READER annulus_tangents

/-- Jacobian of the annulus chart from the straight level -η to the
graph. The two derivative columns are (l,t h′) and (0,h+η). -/
-- BEGIN READER annulus_jacobian
theorem annulus_jacobian (l a η t u : ℝ) :
    (!![l, 0; t * slope a u, rimHeight a u + η] : Matrix (Fin 2) (Fin 2) ℝ).det =
      l * (rimHeight a u + η) := by
  simp [Matrix.det_fin_two]
-- END READER annulus_jacobian

/-- The positive area integrand of the ruled annulus gives exactly
l(a+η); the physical circumference is l. -/
-- BEGIN READER wavy_annulus_area
theorem wavy_annulus_area {l a η : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) (hη : 0 ≤ η) :
    (∫ u in (0 : ℝ)..1, |l * (rimHeight a u + η)|) = l * (a + η) := by
  have hpos (u : ℝ) : 0 ≤ l * (rimHeight a u + η) :=
    mul_nonneg hl (add_nonneg (mul_nonneg ha (sub_nonneg.mpr (cos_le_one _))) hη)
  simp_rw [abs_of_nonneg (hpos _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
  · have hcos : (∫ u in (0:ℝ)..1, cos (2 * π * u)) = 0 := by
      simp_rw [show ∀ u : ℝ, 2*π*u = u*(2*π) by intro u; ring]
      rw [intervalIntegral.integral_comp_mul_right _ (by positivity), integral_cos]
      simp
    unfold rimHeight
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub]
    · simp [hcos]
    · exact intervalIntegrable_const
    · exact (by fun_prop : Continuous (fun u : ℝ => cos (2*π*u))).intervalIntegrable _ _
  · exact (by unfold rimHeight; fun_prop : Continuous (rimHeight a)).intervalIntegrable _ _
  · exact intervalIntegrable_const
-- END READER wavy_annulus_area

/-- Actual hyperbolic area integral of a radial sweep of a straight
horotorus meridian, in either curvature normalization. -/
-- BEGIN READER radial_annulus_area
theorem radial_annulus_area {κ : ℝ} (hκ : 0 < κ) (l s : ℝ) :
    (∫ y in (0:ℝ)..s, l * exp (-κ*y)) = l/κ*(1-exp (-κ*s)) := by
  have H (y : ℝ) : HasDerivAt (fun u : ℝ => -(l/κ)*exp (-κ*u)) (l*exp (-κ*y)) y := by
    convert (((hasDerivAt_exp _).comp y ((hasDerivAt_id y).const_mul (-κ))).const_mul (-(l/κ)))
      using 1
    all_goals simp only [Function.comp_def, id_eq]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => H y)
    ((by fun_prop : Continuous (fun u : ℝ => l * exp (-κ*u))).intervalIntegrable _ _)]
  simp
  ring
-- END READER radial_annulus_area

end RicciFlow.Geometrization.FreeRimAnnulus

#print axioms RicciFlow.Geometrization.FreeRimAnnulus.height_periodic
#print axioms RicciFlow.Geometrization.FreeRimAnnulus.embedded_meridian
#print axioms RicciFlow.Geometrization.FreeRimAnnulus.height_derivative
#print axioms RicciFlow.Geometrization.FreeRimAnnulus.rim_derivative
#print axioms RicciFlow.Geometrization.FreeRimAnnulus.wavy_rim_length
#print axioms RicciFlow.Geometrization.FreeRimAnnulus.annulus_tangents
#print axioms RicciFlow.Geometrization.FreeRimAnnulus.annulus_jacobian
#print axioms RicciFlow.Geometrization.FreeRimAnnulus.wavy_annulus_area
#print axioms RicciFlow.Geometrization.FreeRimAnnulus.radial_annulus_area
