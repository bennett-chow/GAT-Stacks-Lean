/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.RadialPotential
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.SquareMeanAbsolute
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! Squared-distance eikonal identity and its stability under actual Sobolev approximation. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure
  Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The squared original distance obeys the Euclidean eikonal identity almost everywhere,
including when there is a cut locus or the exponential map fails to be injective. -/
theorem ae_normGradSq_squared_distance (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (o : M) :
    let d₂ := fun y => (riemannianEDistOf g o y).toReal ^ 2
    ∀ᵐ y ∂riemannianVolumeMeasure I M g, normGradSqFun g d₂ y = 4 * d₂ y := by
  intro d₂
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let r := fun y : M => (riemannianEDistOf g o y).toReal
  have hL : ∀ x y, edist (r x) (r y) ≤ (1 : ℝ≥0) * riemannianEDistOf g x y :=
    fun x y => LipschitzWith.dist_right o x y
  filter_upwards [Analysis.Sobolev.Chart.ae_mdiff_of_lip g hL] with y hy
  have hd : d₂ = fun z => r z * r z := by funext z; exact pow_two _
  change g.inner y (gradientFun g d₂ y) (gradientFun g d₂ y) = _
  rw [hd, gradientFun_mul_self g hy, SmoothRiemannianMetric.metric_inner_smul_self]
  by_cases ho : o = y
  · subst y
    simp [r, riemannianEDistOf_self]
  · have heq := normGradSq_riemannian_distance_eq_one g hg o y ho hy
    change g.inner y (gradientFun g r y) (gradientFun g r y) = 1 at heq
    rw [heq]
    ring

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem square_error_le (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) {R : ℝ} (hR : 0 ≤ R) (hv : g.inner x v v ≤ 4 * R ^ 2) :
    let W := g.inner x (u - v) (u - v)
    |g.inner x u u - g.inner x v v| ≤ W + 4 * R * Real.sqrt W := by
  intro W
  have hW : 0 ≤ W := metric_inner_self_nonneg g x _
  have hid : g.inner x u u - g.inner x v v = W + 2 * g.inner x v (u - v) := by
    dsimp only [W]
    simp only [map_sub, sub_apply, g.symm x u v]
    ring
  have hsb : Real.sqrt (g.inner x v v) ≤ 2 * R := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, hv.trans_eq (by ring)⟩
  have hc := (abs_inner_le_sqrt_mul_sqrt g x v (u - v)).trans
    (mul_le_mul_of_nonneg_right hsb (Real.sqrt_nonneg W))
  rw [hid]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg hW, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [hc]

/-- The normalized oscillation of |∇b|²−4b is controlled by actual L² value and gradient
errors from squared distance. The estimate needs no pointwise gradient bound on b. -/
theorem squared_distance_calibration_le [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (o : M) {R τ : ℝ} (hR : 0 < R) (hτ : 0 ≤ τ) :
    let U := riemannianBallOf g o R
    let μ := riemannianVolumeMeasure I M g
    let f := fun y => (riemannianEDistOf g o y).toReal ^ 2
    ∀ (b : M → ℝ), ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b U →
      let W := fun y => g.inner y (gradFun g b y - gradFun g f y) (gradFun g b y - gradFun g f y)
      let err := fun y => b y - f y
      IntegrableOn W U μ → IntegrableOn (fun y => err y ^ 2) U μ →
      (∫ y in U, W y ∂μ) ≤ (τ * R) ^ 2 * μ.real U →
      (∫ y in U, err y ^ 2 ∂μ) ≤ (τ * R ^ 2) ^ 2 * μ.real U →
      let H := fun y => |normGradSqFun g b y - 4 * b y|
      IntegrableOn H U μ ∧ (∫ y in U, H y ∂μ) ≤ (τ ^ 2 + 8 * τ) * R ^ 2 * μ.real U := by
  intro U μ f b hb W err hWi hei hW he H
  let ν := μ.restrict U
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hfin := (measure_mono (μ := μ) (s := U) (t := riemannianClosedBallOf g o R)
    (fun y hy => (show riemannianEDistOf g o y < ENNReal.ofReal R from hy).le)).trans_lt
      (hg.closedEBall_isCompact o R).measure_lt_top
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hfin.ne
  have hv : 0 < ν.real univ := by
    simp only [ν, measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (riemannianBall_volume_ne_zero_ne_top g hg o hR).1 hfin.ne
  have hmeas : AEStronglyMeasurable err ν := by
    have hf : Continuous f := continuous_iff_continuousAt.mpr fun x =>
      ((ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o x)).comp
        (continuous_riemannianEDist g o).continuousAt).pow 2
    exact (hb.continuousOn.sub hf.continuousOn).aestronglyMeasurable hU.measurableSet
  have hai : Integrable err ν :=
    ((memLp_two_iff_integrable_sq hmeas).mpr hei).integrable (by norm_num)
  change Integrable W ν at hWi
  change (∫ y, W y ∂ν) ≤ _ at hW
  have hsm : AEStronglyMeasurable (fun y => Real.sqrt (W y)) ν :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hWi.aestronglyMeasurable
  have hs (y : M) : Real.sqrt (W y) ^ 2 = W y := Real.sq_sqrt (metric_inner_self_nonneg _ _ _)
  have hs2 : Integrable (fun y => Real.sqrt (W y) ^ 2) ν := by simp only [hs]; exact hWi
  have hsi := ((memLp_two_iff_integrable_sq hsm).mpr hs2).integrable (by norm_num)
  have hV : ν.real univ = μ.real U := by simp only [ν, measureReal_def, Measure.restrict_apply_univ]
  have hs1 := integral_abs_le_mul_measureReal_of_integral_sq_le ν _ hsi hs2 hv
    (mul_nonneg hτ hR.le) (by simpa only [hs, hV] using hW)
  simp only [abs_of_nonneg (Real.sqrt_nonneg _), hV] at hs1
  have hav := integral_abs_le_mul_measureReal_of_integral_sq_le ν _ hai hei hv
    (mul_nonneg hτ (sq_nonneg R)) (by simpa only [hV] using he)
  rw [hV] at hav
  let B := fun y => W y + (4 * R) * Real.sqrt (W y) + 4 * |err y|
  have hBi : Integrable B ν := (hWi.add (hsi.const_mul _)).add (hai.abs.const_mul _)
  have hpt : ∀ᵐ y ∂ν, H y ≤ B y := by
    filter_upwards [ae_restrict_mem (μ := μ) hU.measurableSet,
      ae_restrict_of_ae (s := U) (ae_normGradSq_squared_distance g hg o)] with y hy hf
    have hd : (riemannianEDistOf g o y).toReal < R := ENNReal.toReal_lt_of_lt_ofReal hy
    have hdb : f y ≤ R ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hd.le 2
    have hsq := square_error_le g y (gradFun g b y) (gradFun g f y) hR.le
      (hf.le.trans (mul_le_mul_of_nonneg_left hdb (by norm_num)))
    change |normGradSqFun g b y - normGradSqFun g f y| ≤ W y + 4 * R * Real.sqrt (W y) at hsq
    change normGradSqFun g f y = 4 * f y at hf
    rw [hf] at hsq
    change |normGradSqFun g b y - 4 * b y| ≤ _
    rw [show normGradSqFun g b y - 4 * b y = (normGradSqFun g b y - 4 * f y) -
      4 * err y by dsimp only [err]; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact add_le_add hsq le_rfl
  have hHm : AEStronglyMeasurable H ν :=
    ((contMDiffOn_inner_gradFun g hU hb hb).continuousOn.sub
      (continuousOn_const.mul hb.continuousOn)).abs.aestronglyMeasurable hU.measurableSet
  have hHi := hBi.mono_nonneg hHm (Eventually.of_forall fun _ => abs_nonneg _) hpt
  refine ⟨hHi, ?_⟩
  have hbound := integral_mono_ae hHi hBi hpt
  change (∫ y, H y ∂ν) ≤ ∫ y, W y + (4 * R) * Real.sqrt (W y) + 4 * |err y| ∂ν at hbound
  have hI₁ : Integrable (fun y => W y + (4 * R) * Real.sqrt (W y)) ν :=
    hWi.add (hsi.const_mul (4 * R))
  rw [integral_add hI₁ (hai.abs.const_mul 4), integral_add hWi (hsi.const_mul (4 * R)),
    integral_const_mul, integral_const_mul] at hbound
  exact hbound.trans (by
    change (∫ y, W y ∂ν) + _ + _ ≤ _
    nlinarith only [hW, mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 4 * R by positivity), hav])

end DifferentialGeometry
