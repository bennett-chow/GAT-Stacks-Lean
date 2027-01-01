/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.L2Stability
import RicciFlow.MeasureTheory.Information.DensityGibbs

/-! # Square entropy bounds pass to positive L2 limits via Gibbs -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace MeasureTheory
/-- An entropy upper envelope passes to a positive continuous L2 limit by the Gibbs bound. -/
theorem integral_sq_entropy_le_of_L2_approximation
    {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : ι → X → ℝ} {w : X → ℝ}
    (hF : ∀ i, Continuous (F i)) (hw : Continuous w) (hpos : ∀ x, 0 < w x)
    {l : Filter ι} [l.NeBot]
    (he : Tendsto (fun i => lpNorm (fun x => F i x - w x) 2 μ) l (𝓝 0))
    {A : ι → ℝ} {a : ℝ} (hA : Tendsto A l (𝓝 a))
    (hb : ∀ i, (∫ x, (F i x) ^ 2 * Real.log ((F i x) ^ 2) ∂μ) -
      (∫ x, (F i x) ^ 2 ∂μ) * Real.log (∫ x, (F i x) ^ 2 ∂μ) ≤ A i) :
    (∫ x, (w x) ^ 2 * Real.log ((w x) ^ 2) ∂μ) -
      (∫ x, (w x) ^ 2 ∂μ) * Real.log (∫ x, (w x) ^ 2 ∂μ) ≤ a := by
  have hmF (i : ι) : MemLp (F i) 2 μ := (hF i).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hmw : MemLp w 2 μ := hw.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlog : Continuous (fun x => Real.log ((w x) ^ 2)) :=
    (hw.pow 2).log (fun x => pow_ne_zero 2 (hpos x).ne')
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hlog.norm.continuousOn
  have hbound (x : X) : ‖Real.log ((w x) ^ 2)‖ ≤ max B 0 :=
    (hB (mem_image_of_mem _ (mem_univ x))).trans (le_max_left _ _)
  have hm : Tendsto (fun i => ∫ x, (F i x) ^ 2 ∂μ) l (𝓝 (∫ x, (w x) ^ 2 ∂μ)) := by
    have h := tendsto_integral_sq_mul_of_lpNorm_sub_tendsto_zero hmF hmw
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : X => (1 : ℝ)) μ)
      (show 0 ≤ (1 : ℝ) by norm_num) (Eventually.of_forall (fun x => by norm_num)) he
    simpa using h
  have hv := tendsto_integral_sq_mul_of_lpNorm_sub_tendsto_zero hmF hmw
    hlog.aestronglyMeasurable (le_max_right B 0) (Eventually.of_forall hbound) he
  have ht := ((hm.sub_const (∫ x, (w x) ^ 2 ∂μ)).add hv).sub
    (Real.continuous_mul_log.continuousAt.tendsto.comp hm)
  have hstep (i : ι) :
      (∫ x, (F i x) ^ 2 ∂μ) - (∫ x, (w x) ^ 2 ∂μ) +
        (∫ x, (F i x) ^ 2 * Real.log ((w x) ^ 2) ∂μ) -
        (∫ x, (F i x) ^ 2 ∂μ) * Real.log (∫ x, (F i x) ^ 2 ∂μ) ≤ A i := by
    have hG := integral_mul_log_sub_ge_mass_sub
      (Eventually.of_forall (fun x => sq_nonneg (F i x)))
      (Eventually.of_forall (fun x => sq_pos_of_pos (hpos x)))
      (hmF i).integrable_sq hmw.integrable_sq
      ((Real.continuous_mul_log.comp ((hF i).pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((hF i).pow 2 |>.mul hlog).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    linarith [hb i]
  have h := le_of_tendsto_of_tendsto ht hA (Eventually.of_forall hstep)
  simpa only [sub_self, zero_add] using h
end MeasureTheory
