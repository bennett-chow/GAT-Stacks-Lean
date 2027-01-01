/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoffIntegral

/-! # Integrability of the native error of each geometric spatial cutoff -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- Honest integrability of each native cutoff error. This is the finite-measure
input for reindexing the integral as kernel expectations. -/
theorem integrable_regularitySpatialCutoff_error
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {Q a b C B R : ℝ} (hQ : 0 < Q) (hb : b < Q) (hC : 0 ≤ C) (hR : 1 ≤ R)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hunit : ∀ z, χ z ∈ Icc (0 : ℝ) 1) (hzero : ∀ z ≥ (2 : ℝ), χ z = 0)
    (hd : ∀ z, |deriv χ z| ≤ C ∧ |deriv (deriv χ) z| ≤ C)
    (Y : ℝ → M → ℝ)
    (hspace : ∀ t ∈ Icc a b, ContMDiff I 𝓘(ℝ) ∞ (Y t))
    (htime : ∀ t ∈ Icc a b, ∀ y, DifferentiableAt ℝ (fun t => Y t y) t)
    (hbound : ∀ t ∈ Icc a b, ∀ y, |Y t y| ≤ B)
    (hJ : UniqueDiffOn ℝ (Icc a b))
    (μ : Measure (Icc a b × M)) [IsFiniteMeasure μ]
    (henergy : Integrable (fun z : Icc a b × M =>
      normGradSqFun (localSignScaledMetric hn Q hQ z.1.val) (Y z.1.val) z.2) μ)
    (herr : Integrable (fun z : Icc a b × M => regularityNativeCutoffError
      (localSignScaledMetric hn Q hQ) (Icc a b) Y z.1.val z.2) μ)
    (hmeas : AEStronglyMeasurable (fun z : Icc a b × M => regularityNativeCutoffError
      (localSignScaledMetric hn Q hQ) (Icc a b)
        (fun t y => Y t y*regularitySpatialCutoff hn Q χ R t y) z.1.val z.2) μ) :
    Integrable (fun z : Icc a b × M => regularityNativeCutoffError
      (localSignScaledMetric hn Q hQ) (Icc a b)
        (fun t y => Y t y*regularitySpatialCutoff hn Q χ R t y) z.1.val z.2) μ := by
  apply ((herr.add (henergy.const_mul 3)).add
    (integrable_const (4*B*C/Q+2*C ^ 2/Q+4*B ^ 2*C ^ 2/Q))).mono' hmeas
  exact ae_of_all μ fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ regularityNativeCutoffError
      (localSignScaledMetric hn Q hQ) (Icc a b)
        (fun t y => Y t y*regularitySpatialCutoff hn Q χ R t y) z.1.val z.2 by
          dsimp [regularityNativeCutoffError]; positivity)]
    have hh := regularitySpatialCutoff_native_error_bound hn hdim hQ hR
      (z.1.property.2.trans_lt hb) hχ hC hunit hzero hd Y z.2
      (hspace _ z.1.property) (htime _ z.1.property z.2) (hbound _ z.1.property z.2)
      (hJ _ z.1.property)
    simpa only [regularityNativeCutoffError,Pi.add_apply,Pi.mul_apply,add_assoc] using hh

end RicciFlow.VolumeDichotomy
