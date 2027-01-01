/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UnitInterval

/-! # Constant upper first variation along a compact segment -/

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Metric

/-- A scalar has zero upper first variation at a point of the segment if a
differentiable real upper support touches it there and has zero derivative. -/
def HasZeroUpperSupportAt (f : unitInterval → ℝ) (t : unitInterval) : Prop :=
  ∃ g : ℝ → ℝ, HasDerivAt g 0 (t : ℝ) ∧ g t = f t ∧
    ∀ᶠ s in 𝓝 t, f s ≤ g (s : ℝ)

private theorem le_left_of_upper_support {f : unitInterval → ℝ} (hf : Continuous f)
    (h : ∀ t, HasZeroUpperSupportAt f t) (s : unitInterval) : f s ≤ f 0 := by
  let π : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hπ : Continuous π := continuous_projIcc
  have hπt (t : unitInterval) : π (t : ℝ) = t := projIcc_val zero_le_one t
  have hπ0 : π (0 : ℝ) = 0 := projIcc_left zero_le_one
  have hmain := image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun x : ℝ => f (π x)) (a := 0) (b := 1) (hf.comp hπ).continuousOn
    (B := fun _ => f 0) (B' := fun _ => 0) (by rw [hπ0]) continuousOn_const
    (fun x _ => (hasDerivAt_const x _).hasDerivWithinAt)
  rw [← hπt s]
  apply hmain _ s.property
  intro x hx r hr
  let t : unitInterval := ⟨x, hx.1, hx.2.le⟩
  obtain ⟨g, hg, he, hnear⟩ := h t
  have hlim : Tendsto π (𝓝[>] x) (𝓝 t) := by
    rw [← hπt t]
    exact hπ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ z in 𝓝[>] x, f (π z) ≤ g z := by
    filter_upwards [hlim.eventually hnear, Icc_mem_nhdsGT_of_mem hx] with z hz hzI
    rwa [show ((π z : unitInterval) : ℝ) = z from
      congrArg Subtype.val (hπt (⟨z, hzI⟩ : unitInterval))] at hz
  have hg' := hg.hasDerivWithinAt.liminf_right_slope_le hr
  apply (hg'.and_eventually (hle.and self_mem_nhdsWithin)).mono
  rintro z ⟨hz, hzle, hxz⟩
  apply lt_of_le_of_lt _ hz
  change slope (fun w => f (π w)) x z ≤ slope g x z
  rw [slope_def_field, slope_def_field]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (mem_Ioi.mp hxz).le)
  change f (π z) - f (π (t : ℝ)) ≤ g z - g (t : ℝ)
  simpa only [hπt, he, sub_le_sub_iff_right] using hzle

/-- Zero upper first variation at every point forces the same scalar
at the two endpoints. The scalar itself need only be continuous. -/
theorem endpoint_eq_of_zero_upper_support {f : unitInterval → ℝ} (hf : Continuous f)
    (h : ∀ t, HasZeroUpperSupportAt f t) : f 1 = f 0 := by
  apply le_antisymm (le_left_of_upper_support hf h 1)
  let rev (t : unitInterval) := f (unitInterval.symm t)
  have hrev : Continuous rev := hf.comp unitInterval.continuous_symm
  have hu (t : unitInterval) : HasZeroUpperSupportAt rev t := by
    obtain ⟨g, hg, he, hm⟩ := h (unitInterval.symm t)
    refine ⟨fun x => g (1 - x), ?_, he, ?_⟩
    · simpa [Function.comp_def] using hg.comp (t : ℝ) ((hasDerivAt_id (t : ℝ)).const_sub 1)
    · exact unitInterval.continuous_symm.continuousAt.tendsto.eventually hm
  simpa [rev] using le_left_of_upper_support hrev hu 1

end Metric
