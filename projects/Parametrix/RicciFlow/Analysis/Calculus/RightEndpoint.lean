/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Topology.Piecewise

/-!
# Genuine one-sided derivatives from right limits

Transfer closed-interval-subtype limits to ordinary right filters, extend
only the initial value, and use convergent actual derivatives to obtain
the one-sided derivative and a first-order norm estimate.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Calculus

/-- The positive part of a closed interval subtype has the ordinary right-limit filter. -/
theorem map_val_nhdsWithin_pos_Icc {b : ℝ} (hb : 0 < b) :
    map (fun h : Icc (0 : ℝ) b => h.val)
      (𝓝[{h : Icc (0 : ℝ) b | 0 < h.val}] ⟨0, ⟨le_rfl, hb.le⟩⟩) = 𝓝[>] (0 : ℝ) := by
  rw [Topology.IsEmbedding.subtypeVal.map_nhdsWithin_eq]
  have he : (Subtype.val : Icc (0 : ℝ) b → ℝ) '' {h | 0 < h.val} = Ioc (0 : ℝ) b := by
    ext x
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨hh, h.property.2⟩
    · intro hx
      exact ⟨⟨x, hx.1.le, hx.2⟩, hx.1, rfl⟩
  rw [he, nhdsWithin_Ioc_eq_nhdsGT hb]

/-- A right limit expressed on a positive closed-interval subtype is an ordinary right limit. -/
theorem tendsto_nhdsGT_iff_Icc {X : Type*} [TopologicalSpace X] {f : ℝ → X}
    {b : ℝ} (hb : 0 < b) {v : X} :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 v) ↔
      Tendsto (fun h : Icc (0 : ℝ) b => f h.val)
        (𝓝[{h : Icc (0 : ℝ) b | 0 < h.val}] ⟨0, ⟨le_rfl, hb.le⟩⟩) (𝓝 v) := by
  rw [← map_val_nhdsWithin_pos_Icc hb, tendsto_map'_iff]
  rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
private theorem update_eventuallyEq {f : ℝ → F} {a t : ℝ} (ht : t ≠ a) (v : F) :
    Function.update f a v =ᶠ[𝓝 t] f := by
  classical
  filter_upwards [isOpen_compl_singleton.mem_nhds ht] with x hx
  exact Function.update_of_ne hx _ _

/-- Updating the initial value to the actual right limit gives the one-sided
initial derivative when the actual positive-time derivatives converge. -/
theorem hasDerivWithinAt_update_of_right_limits {f f' : ℝ → F} {v w : F} {a b : ℝ}
    (hab : a < b) (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hv : Tendsto f (𝓝[>] a) (𝓝 v)) (hw : Tendsto f' (𝓝[>] a) (𝓝 w)) :
    HasDerivWithinAt (Function.update f a v) w (Ici a) a := by
  classical
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (Function.update f a v) (f' t) t :=
    (hf t ht).congr_of_eventuallyEq (update_eventuallyEq ht.1.ne' v)
  apply hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (s := Ioo a b)
  · rw [continuousWithinAt_update_same, sdiff_singleton_eq_self (by simp)]
    exact hv.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
  · exact Ioo_mem_nhdsGT hab
  · exact hw.congr' (eventuallyEq_of_mem (Ioo_mem_nhdsGT hab)
      (fun t ht => (hd t ht).deriv.symm))

/-- A common positive-time derivative bound and genuine right limits give the
first-order bound from the extended initial value, in the existing normed space. -/
theorem norm_sub_le_mul_sub_of_right_limits {f f' : ℝ → F} {v w : F} {a b L : ℝ}
    (hab : a < b) (hf : ∀ t ∈ Ioc a b, HasDerivAt f (f' t) t)
    (hv : Tendsto f (𝓝[>] a) (𝓝 v)) (hw : Tendsto f' (𝓝[>] a) (𝓝 w))
    (hbound : ∀ t ∈ Ioc a b, ‖f' t‖ ≤ L) :
    ∀ t ∈ Ioc a b, ‖f t - v‖ ≤ L * (t - a) := by
  classical
  have he := hasDerivWithinAt_update_of_right_limits hab
    (fun t ht => hf t (Ioo_subset_Ioc_self ht)) hv hw
  have hwb : ‖w‖ ≤ L := le_of_tendsto hw.norm
    (eventually_of_mem (Ioc_mem_nhdsGT hab) hbound)
  let F₀ := Function.update f a v
  let F₁ := Function.update f' a w
  have hd (t : ℝ) (ht : t ∈ Ioc a b) : HasDerivAt F₀ (f' t) t :=
    (hf t ht).congr_of_eventuallyEq (update_eventuallyEq ht.1.ne' v)
  have hc : ContinuousOn F₀ (Icc a b) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · exact he.continuousWithinAt.mono Icc_subset_Ici_self
    · exact (hd t ⟨hlt, ht.2⟩).continuousAt.continuousWithinAt
  have hder (t : ℝ) (ht : t ∈ Ico a b) : HasDerivWithinAt F₀ (F₁ t) (Ici t) t := by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simpa only [F₁, Function.update_self] using he
    · simpa only [F₁, Function.update_of_ne hlt.ne'] using
        (hd t ⟨hlt, ht.2.le⟩).hasDerivWithinAt
  have hbnd (t : ℝ) (ht : t ∈ Ico a b) : ‖F₁ t‖ ≤ L := by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simpa only [F₁, Function.update_self] using hwb
    · simpa only [F₁, Function.update_of_ne hlt.ne'] using hbound t ⟨hlt, ht.2.le⟩
  intro t ht
  have hh := norm_image_sub_le_of_norm_deriv_right_le_segment hc hder hbnd t ⟨ht.1.le, ht.2⟩
  simpa only [F₀, Function.update_self, Function.update_of_ne ht.1.ne'] using hh

end RicciFlow.Analysis.Calculus
