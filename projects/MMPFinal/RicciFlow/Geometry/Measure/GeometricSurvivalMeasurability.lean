/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.GeometricSurvivalComparison
import RicciFlow.Analysis.ODE.SurvivalMeasurability
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Measurability of the actual continuity residual along the geometric flow

The characteristic identity expresses the residual as the time derivative
of a jointly continuous Lagrangian density divided by the positive actual
Jacobian. Parameterized derivative measurability gives the joint result.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.PDE.RicciFlow.Pullback
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
variable [SigmaCompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
/-- The actual continuity residual evaluated along the flow is jointly measurable. -/
theorem measurable_continuityResidual_along_flow
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hode : ∀ x, IsMIntegralCurve (fun s => Φ s x) v)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    {m : M → ℝ} (hm : ContMDiff I 𝓘(ℝ, ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    {ρ : ℝ → M → ℝ}
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2)) :
    Measurable (fun p : ℝ × M => continuityResidual g m v ρ p.1 (Φ p.1 p.2)) := by
  let j : ℝ × M → ℝ := fun p =>
    riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ p.1)) p.2 *
      m (Φ p.1 p.2) / m p.2
  have hj := weightedRiemannianJacobian_family_contMDiff (I := I) g Φ hΦ hm hmpos
  have hρc := hρ.comp (contMDiff_fst.prodMk hΦ)
  have hu := (hρc.mul hj).continuous.comp continuous_swap
  have hd0 := measurable_deriv_with_param (𝕜 := ℝ)
    (f := fun x : M => fun s : ℝ => ρ s (Φ s x) * j (s, x)) hu
  have hd := hd0.comp measurable_swap
  have hc := hd.div hj.continuous.measurable
  convert hc using 1
  funext p
  symm
  change deriv (fun s => ρ s (Φ s p.2) * j (s, p.2)) p.1 / j p = _
  rw [(hasDerivAt_density_mul_weightedJacobian_flow
    g v Φ hode hΦ hm hmpos hρ p.1 p.2).deriv]
  exact mul_div_cancel_right₀ _
    (ne_of_gt (weightedRiemannianJacobian_pos g (Φ p.1) hmpos p.2))
/-- The actual geometric killing weights are jointly measurable in time and initial point. -/
theorem measurable_survivalWeight_geometric_flow
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hode : ∀ x, IsMIntegralCurve (fun s => Φ s x) v)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    {m : M → ℝ} (hm : ContMDiff I 𝓘(ℝ, ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    {ρ : ℝ → M → ℝ}
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2)) :
    Measurable (fun p : ℝ × M => ODE.survivalWeight
      (fun s => max (-continuityResidual g m v ρ s (Φ s p.2)) 0 / ρ s (Φ s p.2)) p.1) := by
  have hr := measurable_continuityResidual_along_flow g v Φ hode hΦ hm hmpos hρ
  have hρc := hρ.comp (contMDiff_fst.prodMk hΦ)
  have hk := (hr.neg.max (measurable_const (a := (0 : ℝ)))).div hρc.continuous.measurable
  exact ODE.measurable_survivalWeight_parameter hk

end DifferentialGeometry.Integral.Measure

