/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentFixedPast
import RicciFlow.Bamler.MetricFlow.PairConvergenceUniqueness

/-! Fixed parabolic rescaling preserves genuine native compact-time
F-convergence. The new complete correspondence is produced from the original
actual window comparisons by the exact intrinsic scaling law and journal6.6. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- Rescale a converging family at one fixed actual length scale and clock.
No rescaled-source convergence or comparison space is an assumption. -/
theorem exists_fixed_parabolic_rescaled_convergence
    {I : Option ℕ → Set ℝ} {A J : Set ℝ}
    (P : ∀ o, MetricFlowPair.{u} (I o))
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (hn : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected)
    (c : ℝ≥0) [NeZero c] (t₀ : ℝ) :
    ∃ D : Correspondence.{u, u} (fun o => ((P o).parabolicRescale c t₀).flow)
        (parabolicTimes (I none) c t₀),
      (∀ s, CompleteSpace (D.Space s)) ∧ (∀ s, SeparableSpace (D.Space s)) ∧
      D.times none = ((P none).parabolicRescale c t₀).times ∧
      ConvergesWithinOnCompacts (fun o => (P o).parabolicRescale c t₀) D ∅ := by
  have hcp : 0 < (c : ℝ)^2 := sq_scale_pos (c := c)
  have hI' : (parabolicTimes (I none) c t₀).OrdConnected :=
    hI.preimage_mono (fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub_right h t₀) hcp.le)
  apply exists_convergesWithinOnCompacts (fun o => (P o).parabolicRescale c t₀) hI' ∅
  intro a b hab ε hε
  let α := (a-t₀)/(c : ℝ)^2
  let β := (b-t₀)/(c : ℝ)^2
  have hα : (c : ℝ)^2*α+t₀ = a := by
    dsimp [α]
    rw [mul_div_cancel₀ _ hcp.ne', sub_add_cancel]
  have hβ : (c : ℝ)^2*β+t₀ = b := by
    dsimp [β]
    rw [mul_div_cancel₀ _ hcp.ne', sub_add_cancel]
  have hw : Icc α β ⊆ I none := by
    intro s hs
    apply (add_mem_parabolicTimes_iff (I := I none) (c := c) (t₀ := t₀)).mp
    apply hab
    constructor
    · have h := mul_le_mul_of_nonneg_left hs.1 hcp.le
      linarith
    · have h := mul_le_mul_of_nonneg_left hs.2 hcp.le
      linarith
  have hwindow : parabolicTimes (Icc α β) c t₀ = Icc a b := by
    rw [parabolicTimes_Icc,hα,hβ]
  have ho := (hn.mono (empty_subset J)) α β hw
  have hε' : 0 < ε/(c : ℝ≥0∞) := ENNReal.div_pos hε.ne' ENNReal.coe_ne_top
  filter_upwards [ho.2.1,ho.2.2.eventually_lt_const hε'] with n hnwin hnsmall
  have hsn : Icc a b ⊆ parabolicTimes (I (some n)) c t₀ :=
    hwindow ▸ parabolicTimes_mono hnwin.1
  refine ⟨hsn,?_⟩
  have hdist := (fDistance_restrict_le_fDistanceWithin (J := ∅) P C n hnwin.1 hw ho.1).trans_lt
    hnsmall
  simp only [empty_inter] at hdist ⊢
  have hscale := fDistance_parabolicRescale c t₀ ((P (some n)).restrict hnwin.1)
    ((P none).restrict hw) ∅
  rw [parabolicTimes_empty] at hscale
  have heq := fDistance_restrict_congr_window ((P (some n)).parabolicRescale c t₀)
    ((P none).parabolicRescale c t₀) hsn hab (parabolicTimes_mono hnwin.1)
      (parabolicTimes_mono hw) hwindow.symm ∅
  rw [heq]
  rw [MetricFlowPair.parabolicRescale_restrict, MetricFlowPair.parabolicRescale_restrict] at hscale
  rw [hscale]
  rw [mul_comm]
  exact (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.mpr (NeZero.ne c)))
    (Or.inl ENNReal.coe_ne_top)).mp hdist

end RicciFlow.VolumeDichotomy
