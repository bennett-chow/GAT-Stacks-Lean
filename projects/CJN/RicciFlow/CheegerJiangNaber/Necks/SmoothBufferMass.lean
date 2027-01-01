/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.BufferPackingMass
import RicciFlow.Geometry.Comparison.ClosedBallGrowth
import RicciFlow.Geometry.Comparison.RicciScale

/-! A dimension-only larger-buffer mass coefficient from actual Ricci curvature. -/

noncomputable section
open Set Metric MeasureTheory Manifold
open scoped ENNReal NNReal Manifold ContDiff
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure

/-- The ambient relative volume coefficient for a net of mesh 1/128. -/
def neckBufferVolumeConstant (n : ℕ) : ℝ :=
  Real.exp (((n : ℝ) - 1) * (2 + 1 / 128)) *
    ((2 + 1 / 128) / ((1 / 128) / 3)) ^ n

theorem neckBufferVolumeConstant_pos (n : ℕ) : 0 < neckBufferVolumeConstant n := by
  unfold neckBufferVolumeConstant
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The neck's own curvature parameter supplies the actual Riemannian
growth bound for the finite-net argument. No absolute noncollapse is used. -/
theorem smooth_neck_buffer_volume_growth
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} {δ : ℝ≥0} (hδ : δ ≤ 1) {η : ℝ} {p : M} :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ N : NeckGeometry (Module.finrank ℝ E) k δ η p,
      RicciBoundedBelow g (((Module.finrank ℝ E : ℝ) - 1) * N.comparisonCurvature) →
      ∀ x : M, riemannianVolumeMeasure I M g (closedBall x (2 + 1 / 128)) ≤
        ENNReal.ofReal (neckBufferVolumeConstant (Module.finrank ℝ E)) *
          riemannianVolumeMeasure I M g (closedBall x ((1 / 128) / 3)) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N hRic x
  let n := Module.finrank ℝ E
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hnR : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  have hδR : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ
  have hK : -1 ≤ N.comparisonCurvature := by
    have hh := N.comparison_lower
    nlinarith [δ.coe_nonneg]
  have hRic1 : RicciBoundedBelow g (-((n : ℝ) - 1) * (1 : ℝ) ^ 2) := by
    apply hRic.mono
    nlinarith only [mul_le_mul_of_nonneg_left hK hnR]
  simpa only [one_mul, neckBufferVolumeConstant] using
    closedBall_volume_le_scaledRicci_power g hg (by norm_num : (0 : ℝ) ≤ 1) hRic1 x
      (by norm_num : (0 : ℝ) < (1 / 128) / 3)
      (by norm_num : (1 / 128 : ℝ) / 3 ≤ 2 + 1 / 128)

/-- S3 and the small-radius branch bound the larger buffer by D(n)^2 B.
The proof constructs the net and derives its cardinal bound from the actual
Riemannian measure. Positive radius floors and finite total mass are absent. -/
theorem smooth_packingMeasure_buffer_le
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} {δ : ℝ≥0} (hδ : δ ≤ 1) {η : ℝ} {p : M} {B : ℝ} :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ N : NeckGeometry (Module.finrank ℝ E) k δ η p,
      RicciBoundedBelow g (((Module.finrank ℝ E : ℝ) - 1) * N.comparisonCurvature) →
      HasAdmissibleNeckPackingBounds N B →
      (∀ x : N.centers, (N.radius x : ℝ) ≤ 1 / 128) →
      neckPackingMeasure k N.centers N.radius (ball p (31 / 16)) ≤
        ENNReal.ofReal (neckBufferVolumeConstant (Module.finrank ℝ E) ^ 2 * B) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N hRic h hsmall
  let ν := riemannianVolumeMeasure I M g
  let : ν.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let D : ℝ≥0 := ⟨neckBufferVolumeConstant (Module.finrank ℝ E),
    (neckBufferVolumeConstant_pos _).le⟩
  apply h.packingMeasure_buffer_le_of_growth hsmall ν (D := D)
  intro x
  have hD : (D : ℝ≥0∞) = ENNReal.ofReal (neckBufferVolumeConstant (Module.finrank ℝ E)) :=
    (ENNReal.ofReal_coe_nnreal (p := D)).symm
  rw [hD]
  exact smooth_neck_buffer_volume_growth g hg hδ N hRic x

end CheegerJiangNaber
