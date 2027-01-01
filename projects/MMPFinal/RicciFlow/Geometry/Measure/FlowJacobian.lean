/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.MetricVariation
import RicciFlow.Geometry.Measure.MetricTraceVariation
import RicciFlow.Geometry.Measure.ParametricJacobian
import DifferentialGeometry.Analysis.ODE.Flow.IntegralCurveTransport

/-!
# Jacobian evolution along complete smooth flows

The divergence law is derived from the actual flow ODE, Cartan's metric
identity, a basis-independent trace contraction, and canonical volume
variation. No desired Jacobian derivative is assumed.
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
/-- The pulled-back metric derivative has trace twice the generating-field divergence. -/
theorem traceTimeDerivMetric_pullback_flow
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hode : ∀ x, IsMIntegralCurve (fun s => Φ s x) v)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (t : ℝ) (x : M) :
    traceTimeDerivMetric (I := I) (fun s => Diffeomorph.pullbackMetric g (Φ s)) t x =
      2 * divergence (LeviCivita g) v (Φ t x) := by
  let e := (Φ t).mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0) x
  let C := (LeviCivita g) v (Φ t x)
  let A := e.symm.toContinuousLinearMap.comp (C.comp e.toContinuousLinearMap)
  have hp (u w : TangentSpace I x) :
      HasDerivAt (fun s => (Diffeomorph.pullbackMetric g (Φ s)).inner x u w)
        ((Diffeomorph.pullbackMetric g (Φ t)).inner x (A u) w +
          (Diffeomorph.pullbackMetric g (Φ t)).inner x u (A w)) t := by
    have h := flow_metric_pairing_hasDerivAt g v Φ hode hΦ t x u w
    simp only [Diffeomorph.pullbackMetric_inner]
    convert h using 1
    rw [cartan_formula_for_lie_deriv_metric]
    change g.inner (Φ t x) (e (A u)) (e w) + g.inner (Φ t x) (e u) (e (A w)) =
      g.inner (Φ t x) (C (e u)) (e w) + g.inner (Φ t x) (e u) (C (e w))
    simp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  have htrace := traceTimeDerivMetric_eq_two_trace_of_pairing
    (fun s => Diffeomorph.pullbackMetric g (Φ s)) t x A hp
  rw [htrace]
  congr 1
  change LinearMap.trace ℝ (TangentSpace I x) A.toLinearMap =
    LinearMap.trace ℝ (TangentSpace I (Φ t x)) C.toLinearMap
  have hA : A.toLinearMap = e.symm.toLinearEquiv.conj C.toLinearMap := by
    ext u
    rfl
  rw [hA, LinearMap.trace_conj']

variable [SigmaCompactSpace M]

/-- The actual volume Jacobian evolves by divergence along the trajectory. -/
theorem hasDerivAt_riemannianJacobian_flow
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hode : ∀ x, IsMIntegralCurve (fun s => Φ s x) v)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (t : ℝ) (x : M) :
    HasDerivAt (fun s => riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ s)) x)
      (divergence (LeviCivita g) v (Φ t x) *
        riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ t)) x) t := by
  have h := hasDerivAt_riemannianJacobian_family g Φ hΦ t x
  rw [traceTimeDerivMetric_pullback_flow g v Φ hode hΦ t x] at h
  exact h.congr_deriv (by ring)
/-- The actual weighted Jacobian evolves by divergence plus the logarithmic
directional derivative of the positive reference density. -/
theorem hasDerivAt_weightedRiemannianJacobian_flow
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hode : ∀ x, IsMIntegralCurve (fun s => Φ s x) v)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    {m : M → ℝ} (hm : ContMDiff I 𝓘(ℝ, ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    (t : ℝ) (x : M) :
    HasDerivAt
      (fun s => riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ s)) x *
        m (Φ s x) / m x)
      ((divergence (LeviCivita g) v (Φ t x) +
          NormedSpace.fromTangentSpace (m (Φ t x))
            ((mfderiv I 𝓘(ℝ, ℝ) m (Φ t x)) (v (Φ t x))) / m (Φ t x)) *
        (riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ t)) x *
          m (Φ t x) / m x)) t := by
  have hj := hasDerivAt_riemannianJacobian_flow g v Φ hode hΦ t x
  have hm' := DifferentialGeometry.Analysis.ODE.hasDerivAt_df_comp_integralCurve
    m hm v (hode x) t
  have hm'' : HasDerivAt (fun s => m (Φ s x))
      (NormedSpace.fromTangentSpace (m (Φ t x))
        ((mfderiv I 𝓘(ℝ, ℝ) m (Φ t x)) (v (Φ t x)))) t := hm'
  have h := (hj.mul hm'').div_const (m x)
  apply h.congr_deriv
  field_simp [ne_of_gt (hmpos (Φ t x)), ne_of_gt (hmpos x)]

end DifferentialGeometry.Integral.Measure

