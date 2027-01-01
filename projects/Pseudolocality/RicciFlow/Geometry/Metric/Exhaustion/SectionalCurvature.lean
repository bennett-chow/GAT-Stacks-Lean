/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Exhaustion.BoundedCurvature
import RicciFlow.Geometry.Curvature.SectionalTensorBound

/-! # Smooth exhaustion from the exact bounded-sectional-curvature hypothesis -/
set_option autoImplicit false
noncomputable section
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
open Set Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Metric
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- The static smooth-exhaustion theorem from bounded sectional curvature,
including dimension one. The full tensor bound is derived internally. -/
theorem exists_complete_smooth_distance_exhaustion_of_sectional_bound
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g x v w| ≤ K) (p : M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ ρ : M → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ ρ ∧ IsProperMap ρ ∧
      (∀ x, 1 + (riemannianEDistOf g p x).toReal ≤ ρ x ∧
        ρ x ≤ C + (riemannianEDistOf g p x).toReal) ∧
      (∀ x, Real.sqrt (g.inner x (gradientFun g ρ x) (gradientFun g ρ x)) ≤ C) ∧
      (∀ x (v : TangentSpace I x), |hessFun g ρ x v v| ≤ C * g.inner x v v) := by
  exact exists_complete_smooth_distance_exhaustion_bounded_hessian g hcomplete
    (by positivity : 0 ≤ Real.sqrt
      (Fintype.card (Fin 4 → Fin (Module.finrank ℝ E)) : ℝ) * (72 * K))
    (fun x => RicciFlow.Geometry.Curvature.rmNorm_le_of_sectional_bound g x hK (hsec x)) p

end RicciFlow.Geometry.Metric
