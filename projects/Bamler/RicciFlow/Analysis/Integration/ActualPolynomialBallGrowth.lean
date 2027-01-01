/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.Volume.HyperbolicGrowth

/-! # Actual polynomial-exponential volume growth at every radius -/
noncomputable section
open Bundle Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Integration
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The actual complete metric has the dimensional small-radius volume factor
as well as exponential large-radius growth under a Ricci lower bound. -/
theorem actual_ball_volume_polynomial_exponential
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p : M) {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : RicciBoundedBelow g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2))) :
    riemannianVolumeMeasure I M g (riemannianBallOf g p R) ≤
      ENNReal.ofReal (
        ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere).real univ *
        R ^ Module.finrank ℝ E *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) := by
  classical
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let cg : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
    g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M :=
    (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  have hEnorm : IsMetricNorm (I := I) (M := M) g := by
    intro x v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hcpt : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      (Metric.closedEBall p (ENNReal.ofReal R)) := by
    have hc := RiemannianMetricComplete.closedEBall_isCompact (I := I) hcomplete p R
    have hset : Metric.closedEBall p (ENNReal.ofReal R) =
        {y | riemannianEDistOf (I := I) g p y ≤ ENNReal.ofReal R} := by
      ext y
      rw [Metric.mem_closedEBall', IsRiemannianManifold.out (I := I)]
      simp only [mem_ofPred_eq, riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
    rw [hset]
    exact hc
  have hvol := riemannianVolumeMeasure_ball_le_hyperbolic_of_isCompact_closedEBall
    (I := I) g hEnorm p hq hR hcpt (fun y v _ => hRic y v)
  have hn : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hmodel : hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R ≤
      R ^ Module.finrank ℝ E * Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R) := by
    simpa only [Nat.sub_add_cancel hn] using
      hyperbolicRadialVolume_le (Module.finrank ℝ E - 1) hq hR.le
  have hh := hvol.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hmodel))
  change riemannianVolumeMeasure I M g
    {y | riemannianEDist I p y < ENNReal.ofReal R} ≤ _ at hh
  change riemannianVolumeMeasure I M g
    {y | riemannianEDistOf g p y < ENNReal.ofReal R} ≤ _
  simp only [riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
  rw [← ENNReal.ofReal_toReal (measure_ne_top
    ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere) univ)] at hh
  simpa only [Measure.real, ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_assoc] using hh

end RicciFlow.Analysis.Integration
