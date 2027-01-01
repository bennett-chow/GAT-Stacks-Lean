/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicSheetMeasure
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-! # Actual Euclidean pushforward bounds for intrinsic exponential charts

Quadratic metric comparison converts the actual multiplicity measure bounds
into bounds for ordinary Euclidean measure on the same ball. This is the
measure input for the Euclidean Poincare transfer, with every volume explicit.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]


open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Euclidean chart measure comparison obtained from actual metric comparison,
actual sheet counts and actual diameter-controlled path lifting. -/
theorem intrinsicFramedExp_pushforward_euclidean_bounds [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (p : M) {s L R Q : ℝ}
    (hL : 0 ≤ L) (hsR : s + L ≤ R) (hQ : 0 < Q)
    (hdiam : ∀ x y : M, Manifold.riemannianEDist I x y ≤ ENNReal.ofReal L)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (hcomp : ∀ x ∈ Metric.ball (0 : E) s, ∀ v : E,
      ‖v‖^2 ≤ Q * G.inner x v v ∧ G.inner x v v ≤ Q * ‖v‖^2) :
    let μ := riemannianVolumeMeasure I M g
    let ν := riemannianVolumeMeasure 𝓘(ℝ, E) E G
    let J := ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E))
    let F := intrinsicFramedExp g hEnorm p
    ν (Metric.ball (0 : E) (s - L)) • μ ≤
      (μ univ * J) • Measure.map F (volume.restrict (Metric.ball (0 : E) s)) ∧
    μ univ • Measure.map F (volume.restrict (Metric.ball (0 : E) s)) ≤
      (J * ν (Metric.ball (0 : E) (s + L))) • μ := by
  let μ := riemannianVolumeMeasure I M g
  let ν := riemannianVolumeMeasure 𝓘(ℝ, E) E G
  let J := ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E))
  let F := intrinsicFramedExp g hEnorm p
  let S := Metric.ball (0 : E) s
  have hνupper : ν.restrict S ≤ J • volume.restrict S := by
    have h := volumeMeasure_restrict_le euclideanMetric G hQ measurableSet_ball
      (fun x hx v => by
        change G.inner x v v ≤ Q * inner ℝ (show E from v) (show E from v)
        rw [real_inner_self_eq_norm_sq]
        exact (hcomp x hx v).2)
    simpa only [riemannianVolumeMeasure_euclideanMetric] using h
  have hνlower : volume.restrict S ≤ J • ν.restrict S := by
    have h := volumeMeasure_restrict_le G euclideanMetric hQ measurableSet_ball
      (fun x hx v => by
        change inner ℝ (show E from v) (show E from v) ≤ Q * G.inner x v v
        rw [real_inner_self_eq_norm_sq]
        exact (hcomp x hx v).1)
    simpa only [riemannianVolumeMeasure_euclideanMetric] using h
  have hF : Measurable F := (intrinsicFrame_smooth g hEnorm p).continuous.measurable
  have hu := Measure.map_mono hνupper hF
  have hl := Measure.map_mono hνlower hF
  rw [Measure.map_smul J hF.aemeasurable] at hu hl
  obtain ⟨hlo, hhi⟩ := intrinsicFramedExp_pushforward_volume_bounds
    g hEnorm G p hL hsR hdiam hloc hmetric
  constructor
  · apply hlo.trans
    change μ univ • Measure.map F (ν.restrict S) ≤ (μ univ * J) • Measure.map F (volume.restrict S)
    rw [mul_smul]
    gcongr
  · change μ univ • Measure.map F (volume.restrict S) ≤ (J * ν (Metric.ball 0 (s + L))) • μ
    calc
      _ ≤ μ univ • (J • Measure.map F (ν.restrict S)) := by gcongr
      _ = J • (μ univ • Measure.map F (ν.restrict S)) := smul_comm ..
      _ ≤ J • (ν (Metric.ball 0 (s + L)) • μ) := by gcongr
      _ = _ := (mul_smul ..).symm

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
