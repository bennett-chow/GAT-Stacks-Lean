/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.ConformalPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# An initially geodesic latitude of a conformal torus

On its periodic covering chart we compute the initial metric curvature, the
connection on the vertical lines, and the transverse derivative of the instantaneous
Ricci-flow rate of their length density.
-/

noncomputable section
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open scoped ContDiff Manifold Topology
namespace RicciFlow.Poincare.GeodesicLatitude

/-- The exponent of a periodic metric on the plane covering a two-torus. -/
def w (x : ℝ) : ℝ := -(Real.sin x)^3 / 6
def wx (x : ℝ) : ℝ := -(Real.sin x)^2 * Real.cos x / 2
def wxx (x : ℝ) : ℝ := (Real.sin x)^3/2 - Real.sin x*(Real.cos x)^2
def exponent (z : ℂ) : ℝ := w z.re

private theorem dw (x : ℝ) : HasDerivAt w (wx x) x := by
  unfold w wx
  convert (((Real.hasDerivAt_sin x).pow 3).neg.div_const 6) using 1
  ring

private theorem dwx (x : ℝ) : HasDerivAt wx (wxx x) x := by
  unfold wx wxx
  convert ((((Real.hasDerivAt_sin x).pow 2).neg.mul (Real.hasDerivAt_cos x)).div_const 2)
    using 1
  simp only [Pi.pow_apply,Pi.neg_apply]
  ring

private theorem dwxx_zero : HasDerivAt wxx (-1) 0 := by
  have h := (((Real.hasDerivAt_sin 0).pow 3).div_const 2).sub
    ((Real.hasDerivAt_sin 0).mul ((Real.hasDerivAt_cos 0).pow 2))
  convert h using 1
  · rfl
  · norm_num [Pi.pow_apply]

theorem exponent_smooth : ContDiff ℝ ∞ exponent := by
  unfold exponent w
  exact (((Real.contDiff_sin.comp Complex.reCLM.contDiff).pow 3).neg.div_const 6)

private theorem real_coordinate {a : ℝ → ℝ} {b : ℝ} (z v : ℂ) (hf : HasDerivAt a b z.re) :
    fderiv ℝ (fun q : ℂ => a q.re) z v = b * v.re := by
  change fderiv ℝ (a ∘ Complex.re) z v = _
  rw [(hf.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt).fderiv]
  simp [mul_comm]

/-- The curvature of the actual initial metric on the universal covering plane. -/
-- BEGIN READER gaussian_curvature
theorem gaussian_curvature (z : ℂ) :
    planeGaussianCurvature (conformalEuclideanMetric exponent exponent_smooth) z =
      -Real.exp (-(2*w z.re)) * wxx z.re := by
  rw [planeGaussianCurvature_conformal]
  have hl := DifferentialGeometry.Analysis.complexDivergence_gradient
    (exponent_smooth.contDiffAt.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) : ContDiffAt ℝ 2 exponent z)
  change fderiv ℝ (fun q => fderiv ℝ exponent q 1) z 1 +
    fderiv ℝ (fun q => fderiv ℝ exponent q Complex.I) z Complex.I = _ at hl
  have he (q v : ℂ) : fderiv ℝ exponent q v = wx q.re * v.re :=
    real_coordinate q v (dw q.re)
  simp_rw [he, Complex.one_re, Complex.I_re, mul_one, mul_zero] at hl
  rw [← hl]
  have hx := real_coordinate z 1 (dwx z.re)
  erw [hx, fderiv_const]
  simp [exponent]
-- END READER gaussian_curvature

/-- At the central latitude the curvature vanishes and its transverse derivative is one. -/
-- BEGIN READER curvature_gradient_zero_latitude
theorem curvature_gradient_zero_latitude :
    let K := fun x : ℝ => planeGaussianCurvature (conformalEuclideanMetric exponent exponent_smooth)
      (x : ℂ)
    K 0 = 0 ∧ HasDerivAt K 1 0 := by
  dsimp only
  simp_rw [gaussian_curvature, Complex.ofReal_re]
  refine ⟨by simp [w,wxx], ?_⟩
  have h := ((((dw 0).const_mul 2).neg.exp).neg).mul dwxx_zero
  convert h using 1
  norm_num [w,wx,wxx]
-- END READER curvature_gradient_zero_latitude

/-- For a vertical coordinate line we evaluate the real component of its
connection acceleration in the actual conformal metric. -/
-- BEGIN READER latitude_connection
theorem latitude_connection (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    (LeviCivita (conformalEuclideanMetric f hf) (fun _ => Complex.I) z Complex.I).re =
      - fderiv ℝ f z (1 : ℂ) := by
  rw [leviCivita_conformalEuclidean hf (differentiableAt_const _)]
  simp [conformalEuclideanCorrection, DifferentialGeometry.Analysis.gradient_complex_re]
-- END READER latitude_connection

/-- At each point of the central latitude its initial connection acceleration vanishes. -/
-- BEGIN READER initially_geodesic
theorem initially_geodesic (z : ℂ) (hz : z.re = 0) :
    LeviCivita (conformalEuclideanMetric exponent exponent_smooth)
      (fun _ => Complex.I) z Complex.I = 0 := by
  rw [leviCivita_conformalEuclidean exponent_smooth (differentiableAt_const _)]
  have hf (v : ℂ) : fderiv ℝ exponent z v = 0 := by
    change fderiv ℝ (fun q : ℂ => w q.re) z v = _
    rw [real_coordinate z v (dw z.re)]
    simp [hz,wx]
  apply Complex.ext <;> simp [conformalEuclideanCorrection, hf,
    DifferentialGeometry.Analysis.gradient_complex_re,
    DifferentialGeometry.Analysis.gradient_complex_im] <;> rfl
-- END READER initially_geodesic

/-- Fixed coordinate circles have length density exp(w); Ricci flow makes its
initial rate -K exp(w). The slope of that rate is -1 at the initially geodesic circle. -/
-- BEGIN READER circumference_rate
theorem circumference_rate :
    let R := fun x : ℝ => -planeGaussianCurvature
      (conformalEuclideanMetric exponent exponent_smooth)
      (x : ℂ) * Real.exp (w x)
    R 0 = 0 ∧ HasDerivAt R (-1) 0 := by
  obtain ⟨hK,hdK⟩ := curvature_gradient_zero_latitude
  dsimp only
  constructor
  · dsimp only at hK
    rw [hK]
    ring
  · convert hdK.neg.mul (dw 0).exp using 1
    norm_num [w,wx]
-- END READER circumference_rate

end RicciFlow.Poincare.GeodesicLatitude

#print axioms RicciFlow.Poincare.GeodesicLatitude.gaussian_curvature
#print axioms RicciFlow.Poincare.GeodesicLatitude.curvature_gradient_zero_latitude
#print axioms RicciFlow.Poincare.GeodesicLatitude.latitude_connection
#print axioms RicciFlow.Poincare.GeodesicLatitude.initially_geodesic
#print axioms RicciFlow.Poincare.GeodesicLatitude.circumference_rate
