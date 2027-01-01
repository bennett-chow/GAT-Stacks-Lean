/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityAnchors

/-! # Replacing varying actual scalar anchors by their subsequential limit

The L1 triangle estimate uses the actual probability measure. It imposes no
measurability or integrability premise on the scalar expression; the Lebesgue
integral is nonnegative extended valued throughout.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- Replacing a scalar anchor costs exactly the absolute anchor difference
in any probability measure, with no extra integrability premise. -/
theorem lintegral_abs_sub_anchor_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) (a W : ℝ) :
    (∫⁻ x, ENNReal.ofReal |f x - W| ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal |f x - a| ∂μ) + ENNReal.ofReal |a - W| := by
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal |f x - a| + ENNReal.ofReal |a - W| ∂μ := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal |f x - W| ≤
        ENNReal.ofReal |f x - a| + ENNReal.ofReal |a - W|
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_sub_le (f x) a W)
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- Convergence of actual anchors and vanishing scalar error preserve the
zero L1 error after normalization to one constant. Probability is needed only
eventually, as occurs on each fixed strict-past time slice of closed rows. -/
theorem tendsto_lintegral_abs_sub_of_anchor_limit {X : Type*} [MeasurableSpace X]
    (μ : ℕ → Measure X) (f : ℕ → X → ℝ) (a : ℕ → ℝ) (W : ℝ)
    (hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (μ i))
    (ha : Tendsto a atTop (𝓝 W))
    (herr : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |f i x - a i| ∂μ i)
      atTop (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |f i x - W| ∂μ i) atTop (𝓝 0) := by
  have hdiff : Tendsto (fun i => ENNReal.ofReal |a i - W|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((ha.sub_const W).abs)
  have hbound : Tendsto
      (fun i => (∫⁻ x, ENNReal.ofReal |f i x - a i| ∂μ i) + ENNReal.ofReal |a i - W|)
      atTop (𝓝 0) := by
    simpa only [add_zero] using herr.add hdiff
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hprob] with i hi
  let : IsProbabilityMeasure (μ i) := hi
  exact lintegral_abs_sub_anchor_le (μ i) (f i) (a i) W

end RicciFlow.VolumeDichotomy
