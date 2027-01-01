/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.DiniComparison

/-!
# Integrating upper supports without endpoint derivatives

Differentiable upper supports control the upper-right Dini derivative. A bound
on the open interval integrates to the closed interval using continuity alone
at its endpoints. No extension beyond the given time slab is required.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
open DifferentialGeometry.PDE.RicciFlow.Extinction.Families
namespace RicciFlow.Analysis

/-- A differentiable upper support gives the corresponding right Dini bound. -/
theorem upperRightDiniLE_of_upper_support {f φ : ℝ → ℝ} {x d C : ℝ}
    (heq : φ x = f x) (hupper : f ≤ᶠ[𝓝[>] x] φ)
    (hderiv : HasDerivAt φ d x) (hd : d ≤ C) : UpperRightDiniLE f x C := by
  intro ε hε
  have ht := hderiv.tendsto_slope.mono_left
    (nhdsWithin_mono x (show Ioi x ⊆ {x}ᶜ from fun y hy => ne_of_gt hy))
  filter_upwards [hupper, ht.eventually (gt_mem_nhds (show d < C + ε by linarith)),
    self_mem_nhdsWithin] with y hy hs hxy
  have hslope : slope f x y ≤ slope φ x y := by
    simp only [slope_def_field]
    exact div_le_div_of_nonneg_right (by rw [heq]; exact sub_le_sub_right hy _)
      (sub_nonneg.mpr (le_of_lt hxy))
  exact hslope.trans hs.le

/-- Subtracting a linear function subtracts its slope from a right Dini bound. -/
theorem upperRightDiniLE_sub_linear {f : ℝ → ℝ} {x C : ℝ}
    (h : UpperRightDiniLE f x C) :
    UpperRightDiniLE (fun t => f t - C * t) x 0 := by
  intro ε hε
  filter_upwards [h ε hε, self_mem_nhdsWithin] with y hy hxy
  have hne : y - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hxy)
  have heq : slope (fun t => f t - C * t) x y = slope f x y - C := by
    simp only [slope_def_field]
    field_simp [hne]
    ring
  rw [heq]
  linarith

/-- Interior right Dini bounds suffice for closed-interval comparison. Endpoint
continuity is used only to pass to limits; no endpoint derivative is assumed. -/
theorem sub_le_mul_sub_of_upperRightDiniLE {f : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, UpperRightDiniLE f x C) :
    f b - f a ≤ C * (b - a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let F : ℝ → ℝ := fun t => f t - C * t
  have hFc : ContinuousOn F (Icc a b) := hc.sub (continuousOn_const.mul continuousOn_id)
  have hm : AntitoneOn F (Ioo a b) := by
    intro x hx y hy hxy
    exact antitoneOn_of_upperRightDiniLE
      (hFc.mono (Icc_subset_Icc hx.1.le hy.2.le))
      (fun z hz => upperRightDiniLE_sub_linear
        (hd z ⟨hx.1.trans_le hz.1, hz.2.trans_le hy.2.le⟩))
      ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  have hright : Tendsto F (𝓝[>] a) (𝓝 (F a)) :=
    (hFc a ⟨le_rfl, hab.le⟩).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ⟨le_rfl, hab⟩))
  have hu : ∀ y ∈ Ioo a b, F y ≤ F a := by
    intro y hy
    apply ge_of_tendsto hright
    filter_upwards [Ioo_mem_nhdsGT hy.1] with x hx
    exact hm ⟨hx.1, hx.2.trans hy.2⟩ hy hx.2.le
  have hleft : Tendsto F (𝓝[<] b) (𝓝 (F b)) :=
    (hFc b ⟨hab.le, le_rfl⟩).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT_of_mem ⟨hab, le_rfl⟩))
  have hba : F b ≤ F a := by
    apply le_of_tendsto hleft
    filter_upwards [Ioo_mem_nhdsLT hab] with y hy
    exact hu y hy
  dsimp only [F] at hba
  linarith

/-- A strict time-budget margin prevents first contact with a barrier. The Dini
bound is required only while the same function remains below that barrier. -/
theorem le_linear_of_dini_bound_below_barrier {f : ℝ → ℝ} {L B C : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hmargin : C * L < B)
    (hc : ContinuousOn f (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, f x ≤ f 0 + B → UpperRightDiniLE f x C) :
    ∀ x ∈ Icc 0 L, f x ≤ f 0 + C * x := by
  have hB : 0 < B := lt_of_le_of_lt (mul_nonneg hC hL) hmargin
  have hstay : ∀ x ∈ Icc 0 L, f x < f 0 + B := by
    by_contra! hn
    obtain ⟨x, hx, hfx⟩ := hn
    have hcompact := hc.upperSemicontinuousOn.isCompact_inter_preimage_Ici
      isCompact_Icc (f 0 + B)
    obtain ⟨c, hcmin⟩ := hcompact.exists_isLeast ⟨x, hx, hfx⟩
    have hcI : c ∈ Icc 0 L := hcmin.1.1
    have hfc : f 0 + B ≤ f c := hcmin.1.2
    have hcpos : 0 < c := by
      rcases hcI.1.eq_or_lt with heq | hcpos
      · rw [← heq] at hfc
        linarith
      · exact hcpos
    have hbound : f c - f 0 ≤ C * (c - 0) := by
      apply sub_le_mul_sub_of_upperRightDiniLE hcpos.le
        (hc.mono (Icc_subset_Icc le_rfl hcI.2))
      intro z hz
      apply hd z ⟨hz.1, hz.2.trans_le hcI.2⟩
      by_contra! hfail
      have hcz : c ≤ z := hcmin.2 ⟨⟨hz.1.le, hz.2.le.trans hcI.2⟩, hfail.le⟩
      exact (not_le_of_gt hz.2) hcz
    have hCL : C * c ≤ C * L := mul_le_mul_of_nonneg_left hcI.2 hC
    linarith
  intro x hx
  have hbound : f x - f 0 ≤ C * (x - 0) := by
    apply sub_le_mul_sub_of_upperRightDiniLE hx.1
      (hc.mono (Icc_subset_Icc le_rfl hx.2))
    intro z hz
    exact hd z ⟨hz.1, hz.2.trans_le hx.2⟩ (hstay z ⟨hz.1.le, hz.2.le.trans hx.2⟩).le
  linarith

end RicciFlow.Analysis
