import IndexTheory.Index.LocalMetricFrame
import IndexTheory.SpinCIndex.ExponentialFrame
import DifferentialGeometry.Geometry.Exponential.BranchTrivialization

/-! Original-metric consumer of the constructed normal-coordinate inputs.
The supplied Pro metric coframe is retained. Compactness discharges the intrinsic
metric/completeness preconditions, with no connectedness or nonemptiness premise.
This fixed-center result does not claim a smooth family of centers or a spinor
curvature identification. -/

noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProNormalFrameConsumer

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- An actual positive-ball normal chart in the prescribed original metric
coframe. All coordinate-field center identities are derived, not assumed. -/
theorem originalMetricCoframe_normal_chart
    (g : SmoothRiemannianMetric I M) (p : M) (q₀ : Index.MetricTangentCoframe g p) :
    ∃ r : ℝ, 0 < r ∧ ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      Φ.source = Metric.ball 0 r ∧ Φ 0 = p ∧
      (∀ v : E, HEq (mfderiv 𝓘(ℝ, E) I Φ 0
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) 0).symm v))
        ((q₀.toContinuousLinearEquiv g).symm v)) ∧
      (∀ v w : E, g.inner (Φ 0) (coordinateVectorField Φ v (Φ 0))
        (coordinateVectorField Φ w (Φ 0)) = inner ℝ v w) ∧
      (∀ v : E, LeviCivita g (coordinateVectorField Φ v) (Φ 0)
        (coordinateVectorField Φ v (Φ 0)) = (0 : E)) := by
  let cg : ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
    g.toContinuousRiemannianMetric
  let _rb : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let _hc : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    (isMetricNorm_of_riemannianBundle g).isContinuousRiemannianBundle
  let _em : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  obtain ⟨r, hr, Φ, hsrc, hcenter, _, hd, hLC, hinner⟩ :=
    exists_prescribedFrame_exponential_ball_chart g (isMetricNorm_of_riemannianBundle g)
      p (q₀.toContinuousLinearEquiv g).symm
  refine ⟨r, hr, Φ, hsrc, hcenter, hd, ?_, hLC⟩
  intro v w
  exact (hinner v w).trans (q₀.inner_symm_continuousLinearEquiv g v w)

#check @originalMetricCoframe_normal_chart
#print axioms originalMetricCoframe_normal_chart

end IndexTheory.SpinCIndex.ProNormalFrameConsumer
