/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.RegularValueContinuity
import RicciFlow.Analysis.Manifold.Coarea.RegularLevel
import RicciFlow.Analysis.Integration.Measure.ReciprocalCauchySchwarz

/-! # Actual regular-level area and gradient estimates -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.Analysis.Manifold.Coarea
open RicciFlow.Analysis.Integration.Measure
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual gradient norm is integrable on every nonzero compact regular level. -/
theorem integrableOn_level_gradient
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    {s : ℝ} (hs : s ≠ 0) (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    IntegrableOn (fun x => Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))
      {x | f x = s} (riemannianHausdorffMeasure g n) := by
  have hK : IsCompact {x : M | f x = s} := by
    apply hc.of_isClosed_subset (isClosed_eq hf.continuous continuous_const)
    intro x hx
    apply subset_tsupport f
    change f x ≠ 0
    rwa [hx]
  exact (continuous_metricGradientNorm g hf).continuousOn.integrableOn_of_subset_isCompact
    hK (isClosed_eq hf.continuous continuous_const).measurableSet (Subset.rfl)
    (compact_support_regularLevel_area_lt_top g hf hc hs hreg).ne

/-- Cauchy–Schwarz on the actual finite regular level controls its area squared
by the gradient and reciprocal-gradient level integrals. -/
theorem level_area_sq_le_gradient_mul_inverseGradient
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    ((riemannianHausdorffMeasure g n).real {x | f x = s}) ^ 2 ≤
      (∫ x in {x | f x = s},
        Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))
          ∂riemannianHausdorffMeasure g n) *
      (∫ x in {x | f x = s},
        (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))⁻¹
          ∂riemannianHausdorffMeasure g n) := by
  have h := measureReal_sq_le_integral_mul_integral_inv
    ((riemannianHausdorffMeasure g n).restrict {x | f x = s})
    (a := fun x => Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))
    (by
      filter_upwards [ae_restrict_mem
        (isClosed_eq hf.continuous continuous_const).measurableSet] with x hx
      exact (metricGradientNorm_pos_iff_mfderiv_ne_zero g hf x).mpr (hreg x hx))
    (integrableOn_level_gradient g hf hc hs.ne' hreg)
    (integrableOn_level_inverseGradient g hf hc hs hreg)
  simpa only [Measure.real, Measure.restrict_apply_univ] using h

/-- A bound for the actual gradient on a positive regular level bounds its area
by the same constant times the reciprocal-gradient level integral. -/
theorem level_area_le_mul_inverseGradient
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    {s L : ℝ} (hs : 0 < s) (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (hL : ∀ x, f x = s →
      Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) ≤ L) :
    (riemannianHausdorffMeasure g n).real {x | f x = s} ≤
      L * (∫ x in {x | f x = s},
        (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))⁻¹
          ∂riemannianHausdorffMeasure g n) := by
  let μ := (riemannianHausdorffMeasure g n).restrict {x | f x = s}
  let : IsFiniteMeasure μ := ⟨by
    simpa only [μ, Measure.restrict_apply_univ] using
      compact_support_regularLevel_area_lt_top g hf hc hs.ne' hreg⟩
  have hi := (integrableOn_level_inverseGradient g hf hc hs hreg).const_mul L
  have h : (∫ _ : M, (1 : ℝ) ∂μ) ≤ ∫ x,
      L * (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))⁻¹ ∂μ := by
    apply integral_mono_ae (integrable_const 1) hi
    filter_upwards [ae_restrict_mem
      (isClosed_eq hf.continuous continuous_const).measurableSet] with x hx
    have hp := (metricGradientNorm_pos_iff_mfderiv_ne_zero g hf x).mpr (hreg x hx)
    simpa only [one_mul, div_eq_mul_inv] using
      (le_div_iff₀ hp).mpr (by simpa only [one_mul] using hL x hx)
  simpa only [integral_const, smul_eq_mul, mul_one, integral_const_mul,
    μ, Measure.real, Measure.restrict_apply_univ] using h

end RicciFlow.Analysis.Manifold.Coarea
