/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.FlowJacobian
import RicciFlow.Geometry.Operator.WeightedDivergence
import RicciFlow.Analysis.ODE.TimeDependentObservable

/-!
# Characteristic density identity with an actual geometric Jacobian

For jointly smooth rho the derivative of rho(Phi_s x) J_s is the
continuity residual times J_s. The construction uses the actual
weighted reference measure and its canonical Jacobian.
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
variable [SigmaCompactSpace M]
/-- The Lagrangian density derivative equals the actual Eulerian continuity residual. -/
theorem hasDerivAt_density_mul_weightedJacobian_flow
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hode : ∀ x, IsMIntegralCurve (fun s => Φ s x) v)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    {m : M → ℝ} (hm : ContMDiff I 𝓘(ℝ, ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    {ρ : ℝ → M → ℝ}
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2)) (t : ℝ) (x : M) :
    HasDerivAt
      (fun s => ρ s (Φ s x) *
        (riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ s)) x *
          m (Φ s x) / m x))
      (continuityResidual g m v ρ t (Φ t x) *
        (riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ t)) x *
          m (Φ t x) / m x)) t := by
  have hj := hasDerivAt_weightedRiemannianJacobian_flow g v Φ hode hΦ hm hmpos t x
  have hr := DifferentialGeometry.Analysis.ODE.hasDerivAt_timeDependent_comp_integralCurve
    g hρ (hode x) t
  have hρt : ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ t) :=
    hρ.comp (contMDiff_const.prodMk contMDiff_id)
  have hj' : HasDerivAt
      (fun s => riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ s)) x *
        m (Φ s x) / m x)
      (weightedDivergence g m v (Φ t x) *
        (riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ t)) x *
          m (Φ t x) / m x)) t := hj
  apply (hr.mul hj').congr_deriv
  rw [continuityResidual, weightedDivergence_smul g m
    (hρt.mdifferentiableAt (by simp)) (v.mdifferentiable (Φ t x)), inner_gradientFun]
  ring
end DifferentialGeometry.Integral.Measure

