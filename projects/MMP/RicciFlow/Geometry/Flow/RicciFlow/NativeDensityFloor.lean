/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFrameForm

/-! # Endpoint density on the ball of a closure center -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A relative lower density on the outer test ball, with no
regularity of the center itself. Use finite endpoint mass to get
integrability of the Radon density. -/
def nativeDensityFloorContract : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (σ : Measure X) [IsFiniteMeasure σ] (S : Set X) (a : X), a ∈ closure S →
    ∀ (d : ℕ) (c D L b t : ℝ), 0 < c → 0 < D → 0 < L → 0 < b → 0 < t →
    (∀ᶠ y in 𝓝[S] a, nativeLogarithmicTest (σ.restrict (Metric.ball a t))
      d c D (L / t ^ d) (fun _ => 1) y) →
    ∀ k : X → ℝ, Measurable k → (∀ z, 0 ≤ k z) →
    (∀ᵐ z ∂σ.restrict (Metric.ball a t), b ≤ t ^ d * k z) →
    let μ := σ.withDensity (fun z => ENNReal.ofReal (k z))
    IsFiniteMeasure μ → c * D * b / (2 * L) ≤ μ.real (Metric.ball a t)

private theorem density_ball {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {σ : Measure X} {k : X → ℝ} (hk : Integrable k σ) (hk0 : ∀ᵐ z ∂σ, 0 ≤ k z)
    (a : X) (t : ℝ) :
    (σ.withDensity (fun z => ENNReal.ofReal (k z))).real (Metric.ball a t) =
      ∫ z in Metric.ball a t, k z ∂σ := by
  rw [← setIntegral_one_eq_measureReal, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    hk.restrict.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ Metric.isOpen_ball.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hk0] with z hz
  simp [ENNReal.toReal_ofReal hz]

/-- First recover integrability from the finite moving measure.
Apply the logarithmic mean to the original measure at nearby
regular points, then cancel the two powers of the outer radius. -/
theorem native_density_floor : nativeDensityFloorContract := by
  intro X _ _ _ σ _ S a ha d c D L b t hc hD hL hb ht hlog k hm hp hk1 μ hμ
  have hk0 := ae_of_all σ hp
  have hk : Integrable k σ := by
    have hh := (integrable_withDensity_iff_integrable_smul₀'
      (hm.ennreal_ofReal.aemeasurable (μ := σ))
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp
      (show Integrable (fun _ => (1 : ℝ)) μ from integrable_const _)
    apply hh.congr
    filter_upwards with z
    rw [ENNReal.toReal_ofReal (hp z), smul_eq_mul, mul_one]
  have h := native_logarithmic_mean S a ha (σ.restrict (Metric.ball a t)) d c D
    (L / t ^ d) hc hD (by positivity) (fun _ => 1) (integrable_const _)
    (Eventually.of_forall fun _ => zero_le_one) continuousAt_const hlog
  rw [setIntegral_one_eq_measureReal] at h
  have hl : c * D * t ^ d ≤ 2 * L * σ.real (Metric.ball a t) := by
    field_simp at h
    linarith only [h]
  have hi := integral_mono_ae (integrable_const b) (hk.restrict.const_mul (t ^ d)) hk1
  rw [setIntegral_const, smul_eq_mul, integral_const_mul] at hi
  rw [density_ball hk hk0 a t, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (pow_pos ht d)
  linarith only [mul_le_mul_of_nonneg_right hl hb.le,
    mul_le_mul_of_nonneg_left hi hL.le]

end DifferentialGeometry.PDE.RicciFlow
end
