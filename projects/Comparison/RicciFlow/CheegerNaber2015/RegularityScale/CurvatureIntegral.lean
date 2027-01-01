/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Manifold
import RicciFlow.CheegerNaber2015.RegularityScale.Moments
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance

/-!
# Curvature integrals from sublevel-volume bounds

On a region of positive finite volume, a regularity-scale volume bound with
exponent 2p yields the geometric average of the genuine curvature norm to
every power 0 < q < p. A tubular-volume estimate also controls the sublevel
set itself.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal Manifold ContDiff
namespace DifferentialGeometry
open Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem lintegral_curvature_le_of_regularityScale_volume (g : SmoothRiemannianMetric I M)
    (U : Set M) {p q : ℝ} (hq : 0 < q) (hqp : q < p) (A : ℝ≥0∞)
    (hvol : ∀ r : ℝ, 0 < r → r ≤ 1 →
      riemannianVolumeMeasure I M g (U ∩ {x | regularityScale g x ≤ r}) ≤
        A * ENNReal.ofReal (r ^ (2 * p))) :
    ∫⁻ x in U, ENNReal.ofReal (riemannCurvatureNorm g x ^ q) ∂riemannianVolumeMeasure I M g ≤
      riemannianVolumeMeasure I M g U + A * ENNReal.ofReal (q / (p - q)) := by
  let μ := riemannianVolumeMeasure I M g
  have hsub (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
      μ.restrict U {x | regularityScale g x ≤ r} ≤ A * ENNReal.ofReal (r ^ (2 * p)) := by
    rw [Measure.restrict_apply (measurableSet_le (continuous_regularityScale g).measurable
      measurable_const), inter_comm]
    exact hvol r hr hr1
  simpa only [Measure.restrict_apply_univ] using
    RegularityScale.lintegral_rpow_le_of_scale_sublevel (μ.restrict U)
      (continuous_riemannCurvatureNorm g).aemeasurable (riemannCurvatureNorm_nonneg g)
      (regularityScale_pos g) (riemannCurvatureNorm_le_inv_sq_regularityScale g) hq hqp A hsub

/-- The normalized Bochner integral with its integrability certificate.
The lower bound v allows the estimate to be uniform over a family of balls. -/
theorem average_curvature_le_of_regularityScale_volume (g : SmoothRiemannianMetric I M)
    (U : Set M) {p q A v : ℝ} (hq : 0 < q) (hqp : q < p) (hA : 0 ≤ A) (hv : 0 < v)
    (hU : v ≤ (riemannianVolumeMeasure I M g).real U)
    (hvol : ∀ r : ℝ, 0 < r → r ≤ 1 →
      riemannianVolumeMeasure I M g (U ∩ {x | regularityScale g x ≤ r}) ≤
        ENNReal.ofReal A * ENNReal.ofReal (r ^ (2 * p))) :
    IntegrableOn (fun x => riemannCurvatureNorm g x ^ q) U (riemannianVolumeMeasure I M g) ∧
      (∫ x in U, riemannCurvatureNorm g x ^ q ∂riemannianVolumeMeasure I M g) /
          (riemannianVolumeMeasure I M g).real U ≤ 1 + A * (q / (p - q)) / v := by
  let μ := riemannianVolumeMeasure I M g
  let f (x : M) := riemannCurvatureNorm g x ^ q
  have hmf : Measurable f := (continuous_riemannCurvatureNorm g).measurable.pow_const q
  have hf0 : 0 ≤ᵐ[μ.restrict U] f :=
    .of_forall fun x => Real.rpow_nonneg (riemannCurvatureNorm_nonneg g x) _
  have h := lintegral_curvature_le_of_regularityScale_volume g U hq hqp (ENNReal.ofReal A) hvol
  have hV : 0 < μ.real U := hv.trans_le hU
  have hUf : μ U ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hV).2.ne
  have hfin : μ U + ENNReal.ofReal A * ENNReal.ofReal (q / (p - q)) ≠ ⊤ := by finiteness
  have hif := ne_top_of_le_ne_top hfin h
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hmf.aestronglyMeasurable hf0).mp hif, ?_⟩
  have hC : 0 ≤ q / (p - q) := div_nonneg hq.le (sub_pos.mpr hqp).le
  have hr := (ENNReal.toReal_le_toReal hif hfin).mpr h
  rw [ENNReal.toReal_add hUf (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal hA,
    ENNReal.toReal_ofReal hC] at hr
  change (∫ x in U, f x ∂μ) / μ.real U ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae hf0 hmf.aestronglyMeasurable]
  calc
    _ ≤ (μ.real U + A * (q / (p - q))) / μ.real U := div_le_div_of_nonneg_right hr hV.le
    _ = 1 + A * (q / (p - q)) / μ.real U := by rw [add_div, div_self hV.ne']
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left (mul_nonneg hA hC) hv hU) 1

/-- The open intrinsic tube around a set, written as a union of open balls. -/
def riemannianTube (g : SmoothRiemannianMetric I M) (r : ℝ) (S : Set M) : Set M :=
  {x | ∃ y ∈ S, x ∈ riemannianBallOf g y r}

/-- The Einstein regularity-scale estimate (1.10) implies the subcritical
curvature integral (1.9), with room between the two exponents. -/
theorem average_curvature_unitBall_of_tube_bound (g : SmoothRiemannianMetric I M)
    (o : M) {p q C v : ℝ} (hq : 0 < q) (hqp : q < p) (hC : 0 ≤ C) (hv : 0 < v)
    (hV : v ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 1))
    (hT : ∀ r : ℝ, 0 < r → r ≤ 1 →
      riemannianVolumeMeasure I M g (riemannianTube g r
        (riemannianBallOf g o 1 ∩ {x | regularityScale g x ≤ r})) ≤
          ENNReal.ofReal C * ENNReal.ofReal (r ^ (2 * p))) :
    IntegrableOn (fun x => riemannCurvatureNorm g x ^ q)
        (riemannianBallOf g o 1) (riemannianVolumeMeasure I M g) ∧
      (∫ x in riemannianBallOf g o 1, riemannCurvatureNorm g x ^ q ∂riemannianVolumeMeasure I M g) /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 1) ≤
          1 + C * (q / (p - q)) / v := by
  apply average_curvature_le_of_regularityScale_volume g _ hq hqp hC hv hV
  intro r hr hr1
  apply (measure_mono ?_).trans (hT r hr hr1)
  intro x hx
  refine ⟨x, hx, ?_⟩
  change riemannianEDistOf g x x < ENNReal.ofReal r
  rw [riemannianEDistOf_self]
  exact ENNReal.ofReal_pos.mpr hr

end DifferentialGeometry
