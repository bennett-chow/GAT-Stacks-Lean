/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.Geometry.Comparison.RiemannianBallVolume
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.ConditionalProbability

/-! Canonical normalized volume on actual Riemannian balls and its inclusion map. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Positive-radius complete Riemannian balls have finite positive actual volume. -/
theorem riemannianBall_volume_ne_zero_ne_top
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {r : ℝ} (hr : 0 < r) :
    riemannianVolumeMeasure I M g (riemannianBallOf g o r) ≠ 0 ∧
      riemannianVolumeMeasure I M g (riemannianBallOf g o r) ≠ ⊤ := by
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hopen : IsOpen (riemannianBallOf g o r) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  constructor
  · apply hopen.measure_ne_zero μ
    refine ⟨o, ?_⟩
    change riemannianEDistOf g o o < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  · apply ne_of_lt
    exact (measure_mono (show riemannianBallOf g o r ⊆ riemannianClosedBallOf g o r from
      fun x hx => (show riemannianEDistOf g o x < ENNReal.ofReal r from hx).le)).trans_lt
        (hg.closedEBall_isCompact o r).measure_lt_top

/-- Positive-radius balls of a complete Riemannian manifold carry their actual
conditional volume probability; its finite positive mass is derived. -/
theorem isProbabilityMeasure_cond_riemannianBall
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (riemannianVolumeMeasure I M g)[|riemannianBallOf g o r] := by
  obtain ⟨h0, hfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg o hr
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 hfin

/-- The conditional volume of the open ball assigns full mass to its actual
closed ball, so restriction to that compact domain loses no mass. -/
theorem cond_riemannianBall_closedBall
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {r : ℝ} (hr : 0 < r) :
    (riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]
      (riemannianClosedBallOf g o r) = 1 := by
  let : IsProbabilityMeasure (riemannianVolumeMeasure I M g)[|riemannianBallOf g o r] :=
    isProbabilityMeasure_cond_riemannianBall g hg o hr
  obtain ⟨h0, hfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg o hr
  apply le_antisymm prob_le_one
  rw [← ProbabilityTheory.cond_apply_self h0 hfin]
  exact measure_mono (show riemannianBallOf g o r ⊆ riemannianClosedBallOf g o r from
    fun x hx => (show riemannianEDistOf g o x < ENNReal.ofReal r from hx).le)

/-- Actual normalized Riemannian volume on the compact closed ball, using the
conditional volume of the open ball and the canonical subtype inclusion. -/
def riemannianBallProbability
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) (r : ℝ) (hr : 0 < r) : ProbabilityMeasure (riemannianClosedBallOf g o r) := by
  let ν := (riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]
  have hK : MeasurableSet (riemannianClosedBallOf g o r) :=
    (isClosed_le (continuous_riemannianEDist g o) continuous_const).measurableSet
  refine ⟨ν.comap Subtype.val, ⟨?_⟩⟩
  rw [comap_subtype_coe_apply hK, image_univ, Subtype.range_coe]
  exact cond_riemannianBall_closedBall g hg o hr

/-- The probability is exactly the pullback of actual conditional volume. -/
@[simp] theorem riemannianBallProbability_toMeasure
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) (r : ℝ) (hr : 0 < r) :
    (riemannianBallProbability g hg o r hr : Measure (riemannianClosedBallOf g o r)) =
      ((riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]).comap Subtype.val := rfl

/-- Pushing the ball probability through the actual inclusion recovers the
canonical conditional Riemannian volume on the original manifold. -/
theorem map_subtype_riemannianBallProbability
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) (r : ℝ) (hr : 0 < r) :
    (riemannianBallProbability g hg o r hr : Measure (riemannianClosedBallOf g o r)).map
      Subtype.val = (riemannianVolumeMeasure I M g)[|riemannianBallOf g o r] := by
  let ν := (riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]
  let : IsProbabilityMeasure ν := isProbabilityMeasure_cond_riemannianBall g hg o hr
  have hK : MeasurableSet (riemannianClosedBallOf g o r) :=
    (isClosed_le (continuous_riemannianEDist g o) continuous_const).measurableSet
  rw [riemannianBallProbability_toMeasure, map_comap_subtype_coe hK]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change ν (riemannianClosedBallOf g o r)ᶜ = 0
  rw [measure_compl hK (measure_ne_top _ _), measure_univ,
    cond_riemannianBall_closedBall g hg o hr, tsub_self]
/-- Lower integrals against the compact ball probability are the actual
conditional Riemannian averages, including arbitrary nonnegative functions. -/
theorem lintegral_riemannianBallProbability
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) (r : ℝ) (hr : 0 < r) (f : M → ℝ≥0∞) :
    (∫⁻ x : riemannianClosedBallOf g o r, f (x : M)
      ∂(riemannianBallProbability g hg o r hr : Measure (riemannianClosedBallOf g o r))) =
      ∫⁻ x, f x ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r] := by
  have hK : MeasurableSet (riemannianClosedBallOf g o r) :=
    (isClosed_le (continuous_riemannianEDist g o) continuous_const).measurableSet
  rw [← map_subtype_riemannianBallProbability g hg o r hr]
  exact (MeasurableEmbedding.subtype_coe hK).lintegral_map f |>.symm

/-- Bochner integrals against the compact ball probability recover the actual
conditional Riemannian averages through the canonical inclusion. -/
theorem integral_riemannianBallProbability
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) (r : ℝ) (hr : 0 < r) (f : M → G) :
    (∫ x : riemannianClosedBallOf g o r, f (x : M)
      ∂(riemannianBallProbability g hg o r hr : Measure (riemannianClosedBallOf g o r))) =
      ∫ x, f x ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r] := by
  have hK : MeasurableSet (riemannianClosedBallOf g o r) :=
    (isClosed_le (continuous_riemannianEDist g o) continuous_const).measurableSet
  rw [← map_subtype_riemannianBallProbability g hg o r hr]
  exact (MeasurableEmbedding.subtype_coe hK).integral_map f |>.symm
end DifferentialGeometry
