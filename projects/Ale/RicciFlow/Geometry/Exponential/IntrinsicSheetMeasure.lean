/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicSheetVolume
import RicciFlow.Geometry.Integration.ParametricMultiplicity
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Actual exponential chart measures compared with base volume

The sheet-count bounds apply to the entire pushforward measure. Thus all
nonnegative test functions can be compared using the same actual source
balls, without choosing inverse branches or assuming chart injectivity.
The base volume is kept as a multiplicative factor; no division by a
possibly zero volume is hidden in the statement.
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

/-- Diameter-controlled path lifting compares the actual exponential chart
pushforward with base volume, using the inner and outer margin-ball volumes. -/
theorem intrinsicFramedExp_pushforward_volume_bounds [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (p : M) {s L R : ℝ}
    (hL : 0 ≤ L) (hsR : s + L ≤ R)
    (hdiam : ∀ x y : M, Manifold.riemannianEDist I x y ≤ ENNReal.ofReal L)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w) :
    let μ := riemannianVolumeMeasure I M g
    let ν := riemannianVolumeMeasure 𝓘(ℝ, E) E G
    let F := intrinsicFramedExp g hEnorm p
    ν (Metric.ball (0 : E) (s - L)) • μ ≤
      μ univ • Measure.map F (ν.restrict (Metric.ball (0 : E) s)) ∧
    μ univ • Measure.map F (ν.restrict (Metric.ball (0 : E) s)) ≤
      ν (Metric.ball (0 : E) (s + L)) • μ := by
  let μ := riemannianVolumeMeasure I M g
  let ν := riemannianVolumeMeasure 𝓘(ℝ, E) E G
  let F := intrinsicFramedExp g hEnorm p
  let N := fun q => {z : E | z ∈ Metric.ball (0 : E) s ∧ F z = q}.encard.toENNReal
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hlocs : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ F (Metric.ball (0 : E) s) :=
    fun x => hloc ⟨x, Metric.ball_subset_ball (by linarith) x.property⟩
  have hinj := (isLocalDiffeomorph_restrict_open
    ⟨Metric.ball (0 : E) s, Metric.isOpen_ball⟩ hlocs).isLocalHomeomorph.isLocallyInjective
  have hmap : Measure.map F (ν.restrict (Metric.ball (0 : E) s)) = μ.withDensity N := by
    apply map_riemannianVolumeMeasure_restrict_eq_withDensity_encard g G
      Metric.isOpen_ball measurableSet_ball (Metric.ball_subset_ball (by linarith))
      (((intrinsicFrame_smooth g hEnorm p).of_le (by simp)).contMDiffOn) hinj
    intro x hx v w
    exact (hmetric x (Metric.ball_subset_ball (by linarith) hx) v w).trans
      (intrinsicFrameMetric_apply g hEnorm p x v w)
  have hscale : μ univ • Measure.map F (ν.restrict (Metric.ball (0 : E) s)) =
      μ.withDensity (fun q => μ univ * N q) := by
    rw [hmap]
    simpa only [Pi.smul_def, smul_eq_mul] using
      (withDensity_smul' (μ univ) N (measure_ne_top μ univ)).symm
  have hcount (q : M) := intrinsicFramedExp_sheet_count_volume_bounds
    g hEnorm G p q hL hsR hdiam hloc hmetric
  change _ ≤ μ univ • Measure.map F (ν.restrict (Metric.ball (0 : E) s)) ∧
    μ univ • Measure.map F (ν.restrict (Metric.ball (0 : E) s)) ≤ _
  rw [hscale]
  constructor
  · rw [← withDensity_const]
    apply withDensity_mono
    exact Filter.Eventually.of_forall fun q => by
      simpa only [μ, ν, N, F, mul_comm] using (hcount q).1
  · rw [← withDensity_const]
    apply withDensity_mono
    exact Filter.Eventually.of_forall fun q => by
      simpa only [μ, ν, N, F, mul_comm] using (hcount q).2

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
