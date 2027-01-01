/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.L2Stability
import Mathlib.Probability.Moments.Variance

/-! # Variance is continuous under L2 approximation -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace ProbabilityTheory
/-- Probability variance is continuous under real L2 convergence. -/
lemma tendsto_variance_of_lpNorm_two_sub_tendsto_zero
    {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : ι → X → ℝ} {g : X → ℝ} {l : Filter ι}
    (hF : ∀ i, MemLp (F i) 2 μ) (hg : MemLp g 2 μ)
    (he : Tendsto (fun i => lpNorm (fun x => F i x - g x) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => variance (F i) μ) l (𝓝 (variance g μ)) := by
  have hm : Tendsto (fun i => ∫ x, (F i x) ^ 2 ∂μ) l (𝓝 (∫ x, (g x) ^ 2 ∂μ)) := by
    have h := tendsto_integral_sq_mul_of_lpNorm_sub_tendsto_zero hF hg
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : X => (1 : ℝ)) μ)
      (show 0 ≤ (1 : ℝ) by norm_num) (Eventually.of_forall (fun x => by norm_num)) he
    simpa using h
  have hv := hm.sub ((tendsto_integral_of_lpNorm_two_sub_tendsto_zero hF hg he).pow 2)
  have hvF : (fun i => variance (F i) μ) =
      (fun i => (∫ x, (F i x) ^ 2 ∂μ) - (∫ x, F i x ∂μ) ^ 2) := by
    funext i
    simpa only [Pi.pow_apply] using variance_eq_sub (hF i)
  rw [hvF, variance_eq_sub hg]
  exact hv
end ProbabilityTheory
