import Continuation.SignatureGeometricHeatTrace.Signature
import Continuation.SignaturePontryaginLimit.Pontryagin

/-! The signed Pontryagin integral obtained from a center-uniform geometric diagonal remainder. -/
noncomputable section
open Manifold DifferentialGeometry MeasureTheory Filter Set IndexTheory IndexTheory.Analysis
open DifferentialGeometry.Integral.Measure
open IndexTheory.Donaldson IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open scoped Manifold ContDiff Topology

namespace Smoothability

private theorem constant_integral_eq_of_uniform_linear_error {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : Integrable f μ)
    (K : ℝ → X → ℝ) (σ C : ℝ)
    (hk : ∀ t > 0, Integrable (K t) μ)
    (hσ : ∀ t > 0, (∫ x, K t x ∂μ) = σ)
    (h : ∀ t > 0, t < 1 → ∀ x, |K t x - f x| ≤ C * t) :
    σ = ∫ x, f x ∂μ := by
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), |σ - ∫ x, f x ∂μ| ≤ μ.real univ * (C * t) := by
    have h1 : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, h1] with t ht ht1
    have ht' : 0 < t := ht
    rw [← hσ t ht', ← integral_sub (hk t ht') hf]
    calc
      _ ≤ ∫ x, |K t x - f x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : X, C * t ∂μ :=
        integral_mono ((hk t ht').sub hf).abs (integrable_const _) (h t ht' ht1)
      _ = _ := by rw [integral_const, smul_eq_mul]
  have hlim : Tendsto (fun t : ℝ => μ.real univ * (C * t)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => μ.real univ * (C * t)) :=
      continuous_const.mul (continuous_const.mul continuous_id)
    simpa only [mul_zero] using (hc.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hb))

local notation "I₄" => 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [IsManifold I₄ ∞ M] [SimplyConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A uniform linear remainder for the actual inserted kernel yields the signed
intersection formula for the original tangent-oriented integral fundamental class. -/
theorem intersectionSignature_eq_third_pontryagin_of_uniform_starTrace
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
    (h : ∃ C : ℝ, ∀ (t : ℝ) (ht : 0 < t), t < 1 → ∀ x : M,
      |LinearMap.trace ℝ (TangentSpace I₄ x [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o x).comp
          (twoFormHeatKernel g o t ht x x)).toLinearMap -
        metricSignatureDensity4 g o x| ≤ C * t) :
    (intersectionSignature (tangentOrientedIntegralClass o)
      (tangentOrientedIntegralClass_isFundamental o) : ℝ) =
      (1 / 3 : ℝ) * integralTopForm g o (pontryaginForm g o) := by
  let μ := riemannianVolumeMeasure I₄ M g
  let _ : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let K (t : ℝ) (x : M) : ℝ := if ht : 0 < t then
    LinearMap.trace ℝ (TangentSpace I₄ x [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o x).comp (twoFormHeatKernel g o t ht x x)).toLinearMap
    else 0
  obtain ⟨C, hC⟩ := h
  rw [integralTopForm_pontryaginForm, ← mul_assoc, one_div_mul_cancel (by norm_num : (3 : ℝ) ≠ 0),
    one_mul]
  apply constant_integral_eq_of_uniform_linear_error μ _
    (integrable_metricSignatureDensity4 g o) K _ C
  · intro t ht
    simpa only [K, dite_eq_left ht] using integrable_twoFormHeatKernel_starTrace g o ht
  · intro t ht
    simpa only [K, dite_eq_left ht] using integral_twoFormHeatKernel_starTrace_eq_signature g o ht
  · intro t ht ht1 x
    simpa only [K, dite_eq_left ht] using hC t ht ht1 x

end Smoothability
