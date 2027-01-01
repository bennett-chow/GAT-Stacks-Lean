/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.RadialGradient
import RicciFlow.Analysis.Integration.Measure.RadialNullSets
import DifferentialGeometry.Analysis.Sobolev.Euclidean.DirichletEnergy.Composition
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! # Exact radial Dirichlet energy and finiteness for compact Lipschitz profiles -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Metric
open scoped NNReal Topology
namespace RicciFlow.Analysis.Euclidean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Rademacher's exceptional radii pull back to a Haar-null set; the origin is
also null. The resulting radial gradient is the actual canonical gradient. -/
theorem ae_norm_gradient_comp_norm (μ : Measure E) [μ.IsAddHaarMeasure]
    {φ : ℝ → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) :
    ∀ᵐ x ∂μ, ‖gradient (fun y : E => φ ‖y‖) x‖ = |deriv φ ‖x‖| := by
  have hd := Integration.Measure.ae_norm_of_ae μ (hφ.ae_differentiableAt (μ := volume))
  filter_upwards [hd, μ.ae_ne 0] with x hx hx0
  exact Calculus.norm_gradient_comp_norm hx0 hx

/-- Exact polar formula for the energy of a Lipschitz radial function. The
coefficient is dimension times the actual unit-ball Haar volume. -/
theorem integral_gradient_comp_norm_sq (μ : Measure E) [μ.IsAddHaarMeasure]
    {φ : ℝ → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) :
    (∫ x, ‖gradient (fun y : E => φ ‖y‖) x‖ ^ 2 ∂μ) =
      (Module.finrank ℝ E : ℝ) * μ.real (ball 0 1) *
        ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * deriv φ r ^ 2 := by
  have he : (fun x : E => ‖gradient (fun y : E => φ ‖y‖) x‖ ^ 2)
      =ᵐ[μ] (fun x => deriv φ ‖x‖ ^ 2) := by
    filter_upwards [ae_norm_gradient_comp_norm μ hφ] with x hx
    rw [hx, sq_abs]
  rw [integral_congr_ae he, integral_fun_norm_addHaar μ (fun r => deriv φ r ^ 2)]
  simp only [nsmul_eq_mul, smul_eq_mul, mul_assoc]

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- A radial profile vanishing beyond one radius has compact support in the
actual Euclidean closed ball. No condition on its negative-radius values is needed. -/
theorem hasCompactSupport_comp_norm_of_eq_zero {φ : ℝ → ℝ} {R : ℝ}
    (hφ : ∀ r, R ≤ r → φ r = 0) : HasCompactSupport (fun x : E => φ ‖x‖) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E) R)
  intro x hx
  apply hφ ‖x‖
  have h : ¬‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hx
  exact (lt_of_not_ge h).le

omit [Nontrivial E] in
/-- A compact radial Lipschitz profile has integrable actual squared gradient. -/
theorem integrable_gradient_comp_norm_sq (μ : Measure E) [μ.IsAddHaarMeasure]
    {φ : ℝ → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) {R : ℝ}
    (hR : ∀ r, R ≤ r → φ r = 0) :
    Integrable (fun x => ‖gradient (fun y : E => φ ‖y‖) x‖ ^ 2) μ := by
  let f (x : E) := φ ‖x‖
  have hf0 : LipschitzWith (C * 1) f := hφ.comp lipschitzWith_one_norm
  have hf : LipschitzWith C f := by simpa only [mul_one] using hf0
  have hc : HasCompactSupport f := hasCompactSupport_comp_norm_of_eq_zero hR
  have hi := hf.integrableOn_norm_fderiv_sq (μ := μ) hc.measure_lt_top.ne
  have hglobal : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ := by
    apply hi.integrable_of_forall_notMem_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ hx]
    simp
  simpa only [gradient, LinearIsometryEquiv.norm_map] using hglobal

/-- The one-dimensional polar energy integral is finite for the same compact
Lipschitz profile, not an additional integrability hypothesis. -/
theorem integrableOn_deriv_sq_radial_weight (μ : Measure E) [μ.IsAddHaarMeasure]
    {φ : ℝ → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) {R : ℝ}
    (hR : ∀ r, R ≤ r → φ r = 0) :
    IntegrableOn (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) * deriv φ r ^ 2)
      (Ioi 0) := by
  have hi := integrable_gradient_comp_norm_sq μ hφ hR
  have he : (fun x : E => ‖gradient (fun y : E => φ ‖y‖) x‖ ^ 2)
      =ᵐ[μ] (fun x => deriv φ ‖x‖ ^ 2) := by
    filter_upwards [ae_norm_gradient_comp_norm μ hφ] with x hx
    rw [hx, sq_abs]
  simpa only [smul_eq_mul] using (integrable_fun_norm_addHaar μ).mp (hi.congr he)

end RicciFlow.Analysis.Euclidean
