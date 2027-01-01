/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.SectionalScalarGap
import RicciFlow.Geometry.Metric.ScalarVarianceComparison
import RicciFlow.Geometry.Hodge.ScalarVariance

/-! # The curvature-produced scalar gap in the Hodge interface

The curvature bound is on the original metric g. The Hodge energy and actual
mean are those of the quadratically comparable metric h. No curvature or
curvature-derivative bound on h, and no lower volume bound, is required.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialForm Integral.Measure Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scalar hypothesis of Hodge coercivity, produced from actual sectional
pinching and metric comparison, with constant `16 * 24^n * L^2 * Q^(n+1)`. -/
theorem integralSmooth_sq_le_of_sectional_metric_comparison
    (g h : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K L Q : ℝ} (hK : 0 < K) (hL : 0 < L) (hQ : 0 < Q)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K)
    (hdiam : ∀ x y : M, Manifold.riemannianEDist I x y ≤ ENNReal.ofReal L)
    (hsmall : 6 * L ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    (hlower : ∀ x : M, ∀ v : TangentSpace I x, g.inner x v v ≤ Q * h.inner x v v)
    (hupper : ∀ x : M, ∀ v : TangentSpace I x, h.inner x v v ≤ Q * g.inner x v v)
    (f : C^∞⟮I, M; ℝ⟯) :
    integralSmooth h (f ^ 2) ≤
      (16 * (24 : ℝ) ^ Module.finrank ℝ E * L ^ 2 * Q ^ (Module.finrank ℝ E + 1)) *
        l2Pairing h 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
          (exteriorDerivative (zeroFormLinearEquiv.symm f)) +
      ((riemannianVolumeMeasure I M h).real Set.univ)⁻¹ * (integralSmooth h f) ^ 2 := by
  apply integralSmooth_sq_le_of_scalar_variance
  apply integral_norm_sub_average_sq_le_of_metric_comparison g h hQ
    (by positivity) hlower hupper f.contMDiff
  exact integral_norm_sub_average_sq_le_of_sectional_bound g hEnorm hK hL hsec hdiam
    hsmall f.contMDiff

end DifferentialGeometry.Geometry.Hodge.Frame
