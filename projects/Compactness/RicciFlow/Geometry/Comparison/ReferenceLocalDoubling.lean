/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.Volume.LocalDoubling
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Bundle.FiberBundleHausdorff
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # Local doubling for the actual bundled reference metric -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Comparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Pinned local Bishop--Gromov doubling applies to the actual complete
bundled metric and its actual balls and volume. Every ambient metric and
norm compatibility instance is constructed from the supplied reference metric. -/
theorem reference_ball_local_doubling
    (q : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete q)
    (x : M) (hn : 2 ≤ Module.finrank ℝ E) {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (hRic : ricciBoundedBelowOn q (riemannianBallOf q x R) (-a / R ^ 2)) :
    riemannianVolumeMeasure I M q (riemannianBallOf q x R) ≤
      ENNReal.ofReal (doublingConstant (Module.finrank ℝ E) a) *
        riemannianVolumeMeasure I M q (riemannianBallOf q x (R / 2)) := by
  let : ConnectedSpace M := ⟨⟨x⟩⟩
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨q.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨q.inner, q.contMDiff.continuous, fun _ _ _ => rfl⟩
  let metricSpace : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := metricSpace.toPseudoEMetricSpace
  let : @CompleteSpace M metricSpace.toUniformSpace := hcomplete.complete
  have hnorm : IsMetricNorm (I := I) q := fun z v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) q z v
  exact localDoubling q hnorm x hn ha hR hRic


/-- On a closed manifold, local doubling passes to actual real ball volumes
without a separate finiteness premise. -/
theorem reference_ball_local_doubling_real [CompactSpace M]
    (q : SmoothRiemannianMetric I M) (x : M) (hn : 2 ≤ Module.finrank ℝ E)
    {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (hRic : ricciBoundedBelowOn q (riemannianBallOf q x R) (-a / R ^ 2)) :
    (riemannianVolumeMeasure I M q).real (riemannianBallOf q x R) ≤
      doublingConstant (Module.finrank ℝ E) a *
        (riemannianVolumeMeasure I M q).real (riemannianBallOf q x (R / 2)) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have he := reference_ball_local_doubling q (RiemannianMetricComplete.of_compact q)
    x hn ha hR hRic
  have hfinite : ENNReal.ofReal (doublingConstant (Module.finrank ℝ E) a) *
      riemannianVolumeMeasure I M q (riemannianBallOf q x (R / 2)) ≠ ⊤ := by finiteness
  have hh := ENNReal.toReal_mono hfinite he
  simpa only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (doublingConstant_pos _ _ hn ha).le, Measure.real] using hh


/-- A fixed local Ricci lower bound gives one scale-independent doubling
constant for every radius whose square is at most the supplied horizon. -/
theorem reference_ball_uniform_doubling_real [CompactSpace M]
    (q : SmoothRiemannianMetric I M) (x : M) (hn : 2 ≤ Module.finrank ℝ E)
    {κ H₀ R : ℝ} (hκ : 0 ≤ κ) (hH : 0 ≤ H₀) (hR : 0 < R) (hscale : R ^ 2 ≤ H₀)
    (hRic : ricciBoundedBelowOn q (riemannianBallOf q x R) (-κ)) :
    (riemannianVolumeMeasure I M q).real (riemannianBallOf q x R) ≤
      doublingConstant (Module.finrank ℝ E) (κ * H₀) *
        (riemannianVolumeMeasure I M q).real (riemannianBallOf q x (R / 2)) := by
  apply reference_ball_local_doubling_real q x hn (mul_nonneg hκ hH) hR
  have hcoef : -(κ * H₀) / R ^ 2 ≤ -κ := by
    apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hscale hκ]
  intro z hz v
  exact (mul_le_mul_of_nonneg_right hcoef (metric_inner_self_nonneg q z v)).trans
    (hRic z hz v)

end RicciFlow.Geometry.Comparison
