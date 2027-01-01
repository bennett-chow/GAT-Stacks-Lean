/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.NormalizedEntropyAverages
import RicciFlow.CheegerJiangNaber.Necks.SmoothBufferMass

/-! An explicit dimension-only coefficient for normalized dyadic entropy averages. -/

noncomputable section
open Set Metric MeasureTheory Manifold
open scoped ENNReal NNReal Manifold ContDiff
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers Integral.Measure

/-- The coefficient remaining after the four provisional packing losses. -/
def neckEntropyAverageConstant (n : ℕ) : ℝ := neckBufferVolumeConstant n ^ 2 * (4 : ℝ) ^ n

theorem neckEntropyAverageConstant_pos (n : ℕ) : 0 < neckEntropyAverageConstant n := by
  exact mul_pos (sq_pos_of_pos (neckBufferVolumeConstant_pos n)) (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The actual smooth normalized estimate is C(n)*B^4*epsilon. The entropy
budget is measured from time two, as in the source. At zero-radius centers
an explicit positive-time upper bound replaces an undefined value at zero.
The entropy hypotheses are still inputs, not consequences claimed here. -/
theorem smooth_average_dyadic_averages_le
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} (hkn : k ≤ Module.finrank ℝ E) {δ : ℝ≥0} (hδ : δ ≤ 1)
    {η : ℝ} {p : M} {B ε : ℝ} (hB : 1 ≤ B) :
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
      ∀ W : ℝ → M → ℝ, Measurable (Function.uncurry W) →
      (∀ x : N.centers, (x : M) ∈ ball p (31 / 16) →
        AntitoneOn (fun t => W t (x : M)) (Ioc 0 2)) →
      (∀ x : N.centers, (x : M) ∈ ball p (31 / 16) → ∃ L : ℝ,
        (∀ t : ℝ, 0 < t → (N.radius x : ℝ) ^ 2 / 4 ≤ t → t ≤ 2 → W t (x : M) ≤ L) ∧
        L - W 2 (x : M) ≤ ε) →
      (neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)))⁻¹ *
        (∫⁻ x in N.centers ∩ ball p (15 / 8),
          ∑' j : ℕ, N.truncatedBallAverage W (dyadicScale (5 + j)) x
            ∂neckPackingMeasure k N.centers N.radius) ≤
        ENNReal.ofReal (neckEntropyAverageConstant (Module.finrank ℝ E) * B ^ 4) *
          ENNReal.ofReal ε := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N hRic h hsmall W hW hmono hbudget
  let ν := riemannianVolumeMeasure I M g
  let : ν.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let D : ℝ≥0 := ⟨neckBufferVolumeConstant (Module.finrank ℝ E),
    (neckBufferVolumeConstant_pos _).le⟩
  have hgrowth (x : M) : ν (closedBall x (2 + 1 / 128)) ≤
      (D : ℝ≥0∞) * ν (closedBall x ((1 / 128) / 3)) := by
    have hD : (D : ℝ≥0∞) = ENNReal.ofReal (neckBufferVolumeConstant (Module.finrank ℝ E)) :=
      (ENNReal.ofReal_coe_nnreal (p := D)).symm
    rw [hD]
    exact smooth_neck_buffer_volume_growth g hg hδ N hRic x
  have hbudget' (x : N.centers) (hx : (x : M) ∈ ball p (31 / 16)) : ∃ L : ℝ,
      (∀ t : ℝ, 0 < t → (N.radius x : ℝ) ^ 2 / 4 ≤ t → t ≤ 2 → W t (x : M) ≤ L) ∧
      L - radiusTruncatedFunction W N.extendedRadius (2 * dyadicScale 5 ^ 2) (x : M) ≤ ε := by
    obtain ⟨L, hL, hε⟩ := hbudget x hx
    refine ⟨L, hL, ?_⟩
    have hf : (N.radius x : ℝ) ^ 2 / 4 ≤ 2 := by
      have hh := (sq_le_sq₀ (N.radius x).coe_nonneg
        (by norm_num : (0 : ℝ) ≤ 1 / 128)).mpr (hsmall x)
      nlinarith
    have ht : max (2 * dyadicScale 5 ^ 2) ((N.radius x : ℝ) ^ 2 / 4) ∈ Ioc (0 : ℝ) 2 :=
      ⟨(by norm_num [dyadicScale] : (0 : ℝ) < 2 * dyadicScale 5 ^ 2).trans_le
        (le_max_left _ _), max_le (by norm_num [dyadicScale]) hf⟩
    have hh := hmono x hx ht (show (2 : ℝ) ∈ Ioc 0 2 by norm_num) ht.2
    simp only [radiusTruncatedFunction, N.extendedRadius_center]
    linarith
  have hh := h.average_dyadic_averages_le_of_growth hB hW hsmall ν hgrowth hmono hbudget'
  apply hh.trans
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  change neckBufferVolumeConstant (Module.finrank ℝ E) ^ 2 * (4 : ℝ) ^ k * B ^ 4 ≤
    (neckBufferVolumeConstant (Module.finrank ℝ E) ^ 2 * (4 : ℝ) ^ Module.finrank ℝ E) * B ^ 4
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hkn)
      (sq_nonneg _)) (by positivity)

end CheegerJiangNaber
