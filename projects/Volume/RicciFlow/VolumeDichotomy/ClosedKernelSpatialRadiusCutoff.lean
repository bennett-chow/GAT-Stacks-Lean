/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Removing spatial radius cutoffs from actual slice integrals -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- At one earlier time, an integrable observable on the actual slice can be
tested on a measurable embedded domain with spatial cutoffs. Positivity of
the physical radius almost everywhere makes the high plateau eventually one.
The cutoff functions can be chosen separately on different time slices. -/
theorem closedKernel_integral_of_spatial_radius_cutoffs
    {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    {e : Z → X} (he : MeasurableEmbedding e) (μ : Measure X)
    (R : Z → ℝ≥0∞) (positive : ∀ᵐ y ∂μ, ∀ z, e z = y → 0 < R z)
    (χ : ℕ → Z → ℝ) (meas : ∀ k, Measurable (χ k)) (unit : ∀ k z, χ k z ∈ Icc 0 1)
    (r : ℕ → ℝ) (shrink : Tendsto r atTop (𝓝 0))
    (high : ∀ k z, ENNReal.ofReal (2 * r k) ≤ R z → χ k z = 1)
    (w : X → ℝ) (hw : Integrable w μ) :
    Tendsto (fun k => ∫ z, χ k z * w (e z) ∂μ.comap e) atTop
      (𝓝 (∫ y in range e, w y ∂μ)) := by
  have pulled : Integrable (w ∘ e) (μ.comap e) :=
    he.integrable_map_iff.mp (by rw [he.map_comap]; exact hw.integrableOn)
  have mapped : ∀ᵐ y ∂(μ.comap e).map e, ∀ z, e z = y → 0 < R z := by
    rw [he.map_comap]
    exact ae_restrict_of_ae positive
  have pos : ∀ᵐ z ∂μ.comap e, 0 < R z :=
    (he.ae_map_iff.mp mapped).mono fun z hz => hz z rfl
  have scale : Tendsto (fun k => ENNReal.ofReal (2 * r k)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (shrink.const_mul 2)
  rw [← he.map_comap μ, he.integral_map]
  apply tendsto_integral_of_dominated_convergence (fun z => ‖w (e z)‖)
    (fun k => (meas k).aestronglyMeasurable.mul pulled.aestronglyMeasurable) pulled.norm
  · intro k
    exact Eventually.of_forall fun z => by
      change ‖χ k z * w (e z)‖ ≤ ‖w (e z)‖
      rw [norm_mul, Real.norm_eq_abs (χ k z), abs_of_nonneg (unit k z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (unit k z).2
  · filter_upwards [pos] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [scale.eventually (Iio_mem_nhds hz)] with k hk
    change w (e z) = χ k z * w (e z)
    rw [high k z hk.le, one_mul]

end RicciFlow.VolumeDichotomy
