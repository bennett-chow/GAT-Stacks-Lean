/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Integral.SquareRootEnergy
import RicciFlow.Analysis.Estimates.VectorPoincare
import RicciFlow.CheegerJiangNaber.Splitting.CoordinateValue
import RicciFlow.Geometry.Operator.VectorHessianGoodPairs

/-! The original splitting map is almost affine along most actual minimizing
segments. The error estimate is rank independent and has an explicit tolerance
chosen using only ambient dimension, curvature scale and requested error.
This is a step toward harmonic-to-product geometry; it does not assert a metric
product approximation or a lower distance bound for the coordinate map. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Tensor0SBundle Integral.Measure
open Geometry.Riemannian
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original splitting's full Hessian budget controls the integral of
the full Hessian norm, with no target-rank factor. -/
theorem IsHarmonicSplittingOnBall.lintegral_sqrt_total_hessian_le
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p : M} {R δ : ℝ} (h : IsHarmonicSplittingOnBall g u p R δ) :
    (∫⁻ x in riemannianBallOf g p R,
      ENNReal.ofReal (Real.sqrt (∑ j, normSq0S g x 2 (hessTensorAt g (u j) x)))
      ∂riemannianVolumeMeasure I M g) ≤
        ENNReal.ofReal (δ / R) * riemannianVolumeMeasure I M g (riemannianBallOf g p R) := by
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g p R
  let ν := μ[|U]
  let F := fun x => ∑ j, normSq0S g x 2 (hessTensorAt g (u j) x)
  let : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    h.mass_ne_zero h.mass_ne_top
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hc : ContinuousOn F U := by
    intro x hx
    have hc : ContinuousAt F x := tendsto_finsetSum _ (fun j _ =>
      continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU (h.smooth j) hx)
    exact hc.continuousWithinAt
  have hm : AEMeasurable F ν := (hc.aemeasurable hU.measurableSet).smul_measure _
  have he : (∫⁻ x, ENNReal.ofReal (F x) ∂ν) ≤ ENNReal.ofReal ((δ / R) ^ 2) * ν univ := by
    rw [measure_univ, mul_one]
    apply (ENNReal.mul_le_mul_iff_right
      (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos h.radius_pos)))
      ENNReal.ofReal_ne_top).mp
    calc
      ENNReal.ofReal (R ^ 2) * (∫⁻ x, ENNReal.ofReal (F x) ∂ν) ≤ ENNReal.ofReal (δ ^ 2) := by
        convert h.hessian.le using 1
        congr 1
        apply lintegral_congr
        intro x
        exact ENNReal.ofReal_sum_of_nonneg (fun j _ => normSq0S_nonneg g x 2 _)
      _ = ENNReal.ofReal (R ^ 2) * ENNReal.ofReal ((δ / R) ^ 2) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        field_simp [ne_of_gt h.radius_pos]
  have hb := lintegral_ofReal_sqrt_le_mul_mass hm (div_nonneg h.tolerance_pos.le h.radius_pos.le) he
  rw [measure_univ, mul_one] at hb
  have heq : (∫⁻ x in U, ENNReal.ofReal (Real.sqrt (F x)) ∂μ) =
      μ U * ∫⁻ x, ENNReal.ofReal (Real.sqrt (F x)) ∂ν := by
    simp only [ν, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
    rw [ENNReal.mul_inv_cancel (show μ U ≠ 0 from h.mass_ne_zero)
      (show μ U ≠ (∞ : ℝ≥0∞) from h.mass_ne_top), one_mul]
  change (∫⁻ x in U, ENNReal.ofReal (Real.sqrt (F x)) ∂μ) ≤ _
  rw [heq]
  exact (mul_le_mul' le_rfl hb).trans_eq (mul_comm _ _)

end CheegerJiangNaber

open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.VolumeComparison
open scoped ENNReal
namespace RicciFlow.Analysis.Estimates

/-- The normalized Hessian chord constant has only ambient dimension and
curvature-scale dependence. -/
private theorem segment_hessian_constant_le
    (n : ℕ) (hn : 2 ≤ n) {q r a : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hscale : q * r ≤ a) :
    16 * ((2 : ℝ) ^ (n - 1) * Real.exp (q * ((n - 1 : ℕ) : ℝ) * (2 * r))) *
      (hyperbolicRadialVolume q (n - 1) (3 * r) / hyperbolicRadialVolume q (n - 1) r) ≤
        2 * normalizedL2PoincareConstant n a := by
  let m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hn1 : 1 ≤ n := by omega
  let Q := hyperbolicRadialVolume q (n - 1) (3 * r) / hyperbolicRadialVolume q (n - 1) r
  have hQ0 : 0 ≤ Q := (div_pos (hyperbolicRadialVolume_pos hq (by positivity))
    (hyperbolicRadialVolume_pos hq hr)).le
  have hQ : Q ≤ Real.exp (3 * a * m) * 3 ^ n := by
    have hb := hyperbolicRadialVolume_ratio_le_power (n - 1) hq hr (by linarith : r ≤ 3 * r)
    rw [show 3 * r / r = (3 : ℝ) by field_simp, Nat.sub_add_cancel hn1] at hb
    apply hb.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hscale hm]
  have he : Real.exp (q * m * (2 * r)) ≤ Real.exp (2 * a * m) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hscale hm]
  have hs := mul_le_mul he hQ hQ0 (Real.exp_pos _).le
  have ht := mul_le_mul_of_nonneg_left hs (show 0 ≤ 16 * (2 : ℝ) ^ (n - 1) by positivity)
  have hexp : Real.exp (2 * a * m) * Real.exp (3 * a * m) = Real.exp (5 * a * m) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (16 * (2 : ℝ) ^ (n - 1)) *
        (Real.exp (2 * a * m) * (Real.exp (3 * a * m) * 3 ^ n)) := by
      nlinarith only [ht]
    _ = _ := by
      rw [← mul_assoc (Real.exp _) (Real.exp _) _, hexp]
      dsimp [normalizedL2PoincareConstant, m]
      ring

end RicciFlow.Analysis.Estimates

noncomputable section
namespace CheegerJiangNaber
open RicciFlow.Analysis.Estimates

/-- A dimension/curvature-scale tolerance for affine behavior of splitting
coordinates along most minimizing segments. It is chosen before the metric,
the radius, the target rank and the original coordinate tuple. -/
def affineSegmentTolerance (n : ℕ) (a ε : ℝ) : ℝ :=
  ε ^ 2 / (2 * normalizedL2PoincareConstant n a + 1)

theorem affineSegmentTolerance_pos (n : ℕ) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < affineSegmentTolerance n a ε := by
  have hc := normalizedL2PoincareConstant_pos n a
  unfold affineSegmentTolerance
  positivity

private theorem affineSegmentTolerance_error_le (n : ℕ) (a : ℝ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hsmall : δ ≤ affineSegmentTolerance n a ε) :
    2 * normalizedL2PoincareConstant n a * δ / ε ≤ ε := by
  have hc := normalizedL2PoincareConstant_pos n a
  have hden : 0 < 2 * normalizedL2PoincareConstant n a + 1 := by positivity
  have hh := (le_div_iff₀ hden).mp hsmall
  apply (div_le_iff₀ hε).mpr
  nlinarith
end CheegerJiangNaber

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Tensor0SBundle Integral.Measure
open Geometry.Riemannian Geometry.Riemannian.Exponential Geometry.Riemannian.VolumeComparison
open RicciFlow.Analysis.Estimates RicciFlow.Geometry.Operator
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original splitting map is almost affine on actual minimizing
geodesics for one measurable collection of endpoint pairs. The discarded
volume is a dimension/curvature constant times δ/ε; no rank factor occurs. -/
theorem IsHarmonicSplittingOnBall.exists_goodPairs_affine
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℕ} {u : Fin k → M → ℝ}
    {p : M} {r δ q a ε : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hscale : q * r ≤ a)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g p (3 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (h : IsHarmonicSplittingOnBall g u p (3 * r) δ) (hε : 0 < ε) :
    let μ := riemannianVolumeMeasure I M g
    let A := riemannianBallOf g p r
    ∃ P : Set (M × M), MeasurableSet P ∧ P ⊆ A ×ˢ A ∧
      μ.prod μ ((A ×ˢ A) \ P) ≤
        ENNReal.ofReal (2 * normalizedL2PoincareConstant (Module.finrank ℝ E) a * δ / ε) *
          (μ A) ^ 2 ∧
      ∀ xy ∈ P, ∃ γ : ℝ → M,
        γ 0 = xy.1 ∧ γ 1 = xy.2 ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧
        Geodesic.IsGeodesic (I := I) g γ ∧ MapsTo γ (Icc (0 : ℝ) 1)
          (riemannianBallOf g p (3 * r)) ∧
        Variation.arcLength (I := I) g γ 0 1 = (riemannianEDistOf g xy.1 xy.2).toReal ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          ‖coordinateValue u (γ t) - ((1 - t) • coordinateValue u xy.1 +
            t • coordinateValue u xy.2)‖ < ε * r := by
  let μ := riemannianVolumeMeasure I M g
  let A := riemannianBallOf g p r
  let U := riemannianBallOf g p (3 * r)
  let V := μ A
  let C := (2 : ℝ) ^ (Module.finrank ℝ E - 1) *
    Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))
  let Q := hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (3 * r) /
    hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r
  have hδ0 := h.tolerance_pos.le
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hQ0 : 0 ≤ Q := (div_pos (hyperbolicRadialVolume_pos hq (by positivity))
    (hyperbolicRadialVolume_pos hq hr)).le
  have hopen (s : ℝ) : IsOpen (riemannianBallOf g p s) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hmass : μ U ≤ ENNReal.ofReal Q * V :=
    riemannianBallOf_volume_le_hyperbolic_ratio g hg p hq hr (by linarith) hRic
  have hroot : (∫⁻ x in U, ENNReal.ofReal (Real.sqrt
      (∑ j, normSq0S g x 2 (hessTensorAt g (u j) x))) ∂μ) ≤
        ENNReal.ofReal (δ / r) * ENNReal.ofReal Q * V := by
    apply h.lintegral_sqrt_total_hessian_le.trans
    have hd : δ / (3 * r) ≤ δ / r :=
      div_le_div_of_nonneg_left h.tolerance_pos.le hr (by linarith)
    exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hd) hmass).trans_eq (mul_assoc _ _ _).symm
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  obtain ⟨P, hPm, hPsub, hPmass, hPerr⟩ := exists_measurable_goodPairs_tuple_affine_error
    g hEnorm hn p hq hr (hopen r).measurableSet (hopen r).measurableSet
    (subset_refl A) (subset_refl A) (hopen (3 * r)) (subset_refl U) hRic h.smooth
    (ENNReal.ofReal (ε * r)) (ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos hε hr)))
    ENNReal.ofReal_ne_top
  refine ⟨P, hPm, hPsub, ?_, ?_⟩
  · apply hPmass.trans
    have hraw := mul_le_mul' (le_refl (ENNReal.ofReal (4 * r) * ENNReal.ofReal C *
      ENNReal.ofReal (2 * r) * (V + V))) hroot
    apply (ENNReal.div_le_div_right hraw (ENNReal.ofReal (ε * r))).trans
    calc
      _ = (ENNReal.ofReal (4 * r) * ENNReal.ofReal C * ENNReal.ofReal (2 * r) * 2 *
          ENNReal.ofReal (δ / r) * ENNReal.ofReal Q / ENNReal.ofReal (ε * r)) * V ^ 2 := by
        simp only [div_eq_mul_inv]
        ring
      _ = ENNReal.ofReal ((4 * r) * C * (2 * r) * 2 * (δ / r) * Q / (ε * r)) * V ^ 2 := by
        congr 1
        rw [ENNReal.ofReal_div_of_pos (mul_pos hε hr)]
        simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal (16 * C * Q * δ / ε) * V ^ 2 := by
        congr 2
        field_simp [ne_of_gt hr, ne_of_gt hε]
        ring
      _ ≤ _ := by
        apply mul_le_mul' _ le_rfl
        apply ENNReal.ofReal_le_ofReal
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (segment_hessian_constant_le (Module.finrank ℝ E) hn hq hr hscale)
          h.tolerance_pos.le) hε.le
  · intro xy hxy
    refine ⟨minJoin g hEnorm xy.1 xy.2, minJoin_zero _ _ _ _, minJoin_one _ _ _ _,
      intrinsicGeodesic_contMDiff g hEnorm xy.1 (minimizingVec g hEnorm xy.1 xy.2),
      intrinsicGeodesic_isGeodesic g hEnorm xy.1 (minimizingVec g hEnorm xy.1 xy.2), ?_,
      minJoin_arcLength g hEnorm xy.1 xy.2, ?_⟩
    · intro t ht
      exact minJoin_mem_ball_three_mul g hEnorm p hr (hPsub hxy).1 (hPsub hxy).2 ht
    · intro t ht
      have he := hPerr xy hxy t ht
      rw [← ofReal_norm] at he
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hε hr)).mp he

/-- A tolerance fixed by dimension, curvature scale and requested error
makes both the excluded pair fraction and the uniform-in-time coordinate
error small. The original map and genuine minimizing paths are retained. -/
theorem IsHarmonicSplittingOnBall.exists_goodPairs_affine_of_tolerance
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℕ} {u : Fin k → M → ℝ}
    {p : M} {r δ q a ε : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hscale : q * r ≤ a)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g p (3 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (h : IsHarmonicSplittingOnBall g u p (3 * r) δ) (hε : 0 < ε)
    (hsmall : δ ≤ affineSegmentTolerance (Module.finrank ℝ E) a ε) :
    let μ := riemannianVolumeMeasure I M g
    let A := riemannianBallOf g p r
    ∃ P : Set (M × M), MeasurableSet P ∧ P ⊆ A ×ˢ A ∧
      μ.prod μ ((A ×ˢ A) \ P) ≤
        ENNReal.ofReal ε *
          (μ A) ^ 2 ∧
      ∀ xy ∈ P, ∃ γ : ℝ → M,
        γ 0 = xy.1 ∧ γ 1 = xy.2 ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧
        Geodesic.IsGeodesic (I := I) g γ ∧ MapsTo γ (Icc (0 : ℝ) 1)
          (riemannianBallOf g p (3 * r)) ∧
        Variation.arcLength (I := I) g γ 0 1 = (riemannianEDistOf g xy.1 xy.2).toReal ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          ‖coordinateValue u (γ t) - ((1 - t) • coordinateValue u xy.1 +
            t • coordinateValue u xy.2)‖ < ε * r := by
  obtain ⟨P, hPm, hPsub, hPmass, hPgeo⟩ := h.exists_goodPairs_affine hg hn hr hq hscale hRic hε
  refine ⟨P, hPm, hPsub, hPmass.trans ?_, hPgeo⟩
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (affineSegmentTolerance_error_le
    (Module.finrank ℝ E) a hε h.tolerance_pos.le hsmall)) le_rfl

end CheegerJiangNaber
