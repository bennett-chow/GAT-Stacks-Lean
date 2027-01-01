/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.RadiusFloorPacking
import RicciFlow.Geometry.Comparison.ClosedBallGrowth
import RicciFlow.Geometry.Comparison.RicciScale

/-! Actual Riemannian volume comparison supplies the positive-floor packing base. -/

noncomputable section
open Set Metric MeasureTheory Manifold
open scoped ENNReal NNReal Manifold ContDiff
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure

/-- Relative volume coefficient at the separation radius of a neck with a
positive radius floor. It depends only on dimension and the floor. -/
def radiusFloorVolumeConstant (n : ℕ) (ℓ : ℝ) : ℝ :=
  Real.exp (((n : ℝ) - 1) * (2 + (neckTau n : ℝ) ^ 2 * ℓ)) *
    ((2 + (neckTau n : ℝ) ^ 2 * ℓ) / ((neckTau n : ℝ) ^ 2 * ℓ / 3)) ^ n

theorem radiusFloorVolumeConstant_pos (n : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    0 < radiusFloorVolumeConstant n ℓ := by
  have hτ : 0 < (neckTau n : ℝ) := by exact_mod_cast neckTau_pos n
  unfold radiusFloorVolumeConstant
  positivity

/-- The fixed induction-base constant, with floor 2^(-10). -/
def smoothPackingBaseConstant (n : ℕ) : ℝ :=
  radiusFloorPackingConstant n ((2 : ℝ) ^ 10)⁻¹
    (radiusFloorVolumeConstant n ((2 : ℝ) ^ 10)⁻¹)

theorem smoothPackingBaseConstant_pos (n : ℕ) : 0 < smoothPackingBaseConstant n :=
  radiusFloorPackingConstant_pos n (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- On the actual complete Riemannian metric, a positive radius floor gives
admissible packing bounds with an explicit dimension-and-floor coefficient.
The Ricci hypothesis uses the neck's own comparison curvature. No volume
ratio, cardinality, harmonic map or prior packing estimate is assumed. -/
theorem smooth_hasAdmissiblePackingBounds_of_radius_floor
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} (hkn : k ≤ Module.finrank ℝ E) {δ : ℝ≥0} (hδ : δ ≤ 1)
    {η : ℝ} {p : M} {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ N : NeckGeometry (Module.finrank ℝ E) k δ η p,
      RicciBoundedBelow g (((Module.finrank ℝ E : ℝ) - 1) * N.comparisonCurvature) →
      (∀ x : N.centers, ℓ ≤ (N.radius x : ℝ)) →
      HasAdmissibleNeckPackingBounds N
        (radiusFloorPackingConstant (Module.finrank ℝ E) ℓ
          (radiusFloorVolumeConstant (Module.finrank ℝ E) ℓ)) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N hRic hfloor
  let n := Module.finrank ℝ E
  let σ := (neckTau n : ℝ) ^ 2 * ℓ
  have hτ : 0 < (neckTau n : ℝ) := by exact_mod_cast neckTau_pos n
  have hσ : 0 < σ := mul_pos (pow_pos hτ 2) hℓ
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hnR : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  have hδR : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ
  have hK : -1 ≤ N.comparisonCurvature := by
    have hh := N.comparison_lower
    nlinarith [δ.coe_nonneg]
  have hRic1 : RicciBoundedBelow g (-((n : ℝ) - 1) * (1 : ℝ) ^ 2) := by
    apply hRic.mono
    nlinarith only [mul_le_mul_of_nonneg_left hK hnR]
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let D : ℝ≥0 := ⟨radiusFloorVolumeConstant n ℓ,
    (radiusFloorVolumeConstant_pos n hℓ).le⟩
  apply N.hasAdmissiblePackingBounds_of_radius_floor_growth hkn hδ hℓ hℓ1 hfloor μ (D := D)
  intro x
  change μ (closedBall x (2 + σ)) ≤ (D : ℝ≥0∞) * μ (closedBall x (σ / 3))
  have hh := closedBall_volume_le_scaledRicci_power g hg (by norm_num : (0 : ℝ) ≤ 1)
    hRic1 x (by positivity : 0 < σ / 3) (by linarith : σ / 3 ≤ 2 + σ)
  have hD : (D : ℝ≥0∞) = ENNReal.ofReal (radiusFloorVolumeConstant n ℓ) :=
    (ENNReal.ofReal_eq_coe_nnreal (radiusFloorVolumeConstant_pos n hℓ).le).symm
  rw [hD]
  simpa only [one_mul, radiusFloorVolumeConstant] using hh

/-- The actual smooth induction base has a constant depending only on
ambient dimension. It covers every initial dyadic floor j<=10. No
noncollapse, provisional packing estimate or harmonic map is required. -/
theorem smooth_hasAdmissiblePackingBounds_of_initial_dyadic_floor
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} (hkn : k ≤ Module.finrank ℝ E) {δ : ℝ≥0} (hδ : δ ≤ 1)
    {η : ℝ} {p : M} {j : ℕ} (hj : j ≤ 10) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ N : NeckGeometry (Module.finrank ℝ E) k δ η p,
      RicciBoundedBelow g (((Module.finrank ℝ E : ℝ) - 1) * N.comparisonCurvature) →
      (∀ x : N.centers, ((2 : ℝ) ^ j)⁻¹ ≤ (N.radius x : ℝ)) →
      HasAdmissibleNeckPackingBounds N (smoothPackingBaseConstant (Module.finrank ℝ E)) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N hRic hfloor
  apply smooth_hasAdmissiblePackingBounds_of_radius_floor g hg hkn hδ
    (by positivity : 0 < ((2 : ℝ) ^ 10)⁻¹) (by norm_num) N hRic
  intro x
  exact (inv_anti₀ (by positivity : 0 < (2 : ℝ) ^ j)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)).trans (hfloor x)

end CheegerJiangNaber
