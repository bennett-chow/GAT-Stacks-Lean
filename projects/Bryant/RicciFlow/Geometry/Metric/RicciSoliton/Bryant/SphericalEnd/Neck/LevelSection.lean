/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.TrimmedSides
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.CollarTransfer
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Recentering a cylindrical collar at a potential level

An axial derivative of fixed sign and a common bracket on the two end sections
give a unique root on every axial fibre. Compactness of the graph makes the
height continuous. Vertical translation by this height gives an open collar
with an exact level as its middle and preserves the required buffers up to the
height displacement.
-/

open Set Function Topology
open scoped Topology ContinuousMap
noncomputable section
namespace BryantBlueprint.SphericalEnd

variable {A X : Type*} [TopologicalSpace A]

/-- The height of the common level is continuous in the compact link variable.
Strict increase is required only on the finite bracket. -/
theorem exists_continuous_level_height [CompactSpace A] [T2Space A] (F : A × ℝ → ℝ)
    (hF : Continuous F) {d c : ℝ} (hd : 0 ≤ d)
    (hbracket : ∀ a, F (a, -d) ≤ c ∧ c ≤ F (a, d))
    (hmono : ∀ a, StrictMonoOn (fun t => F (a, t)) (Icc (-d) d)) :
    ∃ u : C(A, ℝ), ∀ a, u a ∈ Icc (-d) d ∧ F (a, u a) = c := by
  let K : Set (A × ℝ) := (univ ×ˢ Icc (-d) d) ∩ F ⁻¹' {c}
  have hc : IsCompact K := (isCompact_univ.prod isCompact_Icc).inter_right
    (isClosed_singleton.preimage hF)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let π : K → A := fun p => p.val.1
  have hb : Bijective π := by
    constructor
    · intro p q hp
      apply Subtype.ext
      refine Prod.ext hp ?_
      have heq : p.val.1 = q.val.1 := hp
      apply (hmono p.val.1).injOn p.property.1.2 q.property.1.2
      change F (p.val.1, p.val.2) = F (p.val.1, q.val.2)
      rw [show F (p.val.1, p.val.2) = c from p.property.2, heq]
      exact (show F (q.val.1, q.val.2) = c from q.property.2).symm
    · intro a
      have hcont := hF.comp (continuous_const (y := a) |>.prodMk continuous_id)
      obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc (neg_le_self hd) hcont.continuousOn (hbracket a)
      exact ⟨⟨(a, t), ⟨⟨mem_univ _, ht⟩, ht'⟩⟩, rfl⟩
  let E := Equiv.ofBijective π hb
  let H := Continuous.homeoOfEquivCompactToT2 (f := E) (continuous_fst.comp continuous_subtype_val)
  refine ⟨⟨fun a => (H.symm a).val.2,
    continuous_snd.comp (continuous_subtype_val.comp H.symm.continuous)⟩, fun a => ?_⟩
  have h := (H.symm a).property
  have heq : (H.symm a).val.1 = a := H.apply_symm_apply a
  refine ⟨h.1.2, ?_⟩
  exact (congrArg (fun z => F (z, (H.symm a).val.2)) heq.symm).trans h.2

/-- Translating the line by a continuous height preserves the whole collar chart. -/
def shiftCollar (u : C(A, ℝ)) : A × ℝ ≃ₜ A × ℝ where
  toFun p := (p.1, p.2 + u p.1)
  invFun p := (p.1, p.2 - u p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (u.continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (u.continuous.comp continuous_fst))

/-- Recentering by height at most `d` loses at most `d` in the axial buffers.
This closed-band estimate is used to retain the ball containing the short band. -/
theorem collarBand_comp_shift_subset {d : ℝ} (e : A × ℝ → X) (u : C(A, ℝ))
    (hu : ∀ a, u a ∈ Icc (-d) d) :
    collarBand (e ∘ shiftCollar u) ⊆ e '' (univ ×ˢ Icc (-(1 + d)) (1 + d)) := by
  rintro _ ⟨⟨a, t⟩, ⟨_, ht⟩, rfl⟩
  refine ⟨(a, t + u a), ⟨mem_univ _, ?_⟩, rfl⟩
  have h := hu a
  exact ⟨by linarith [ht.1, h.1], by linarith [ht.2, h.2]⟩

/-- The recentered long band remains inside the original region of curvature control. -/
theorem openCollarBand_comp_shift_subset {d b : ℝ} (e : A × ℝ → X) (u : C(A, ℝ))
    (hu : ∀ a, u a ∈ Icc (-d) d) :
    openCollarBand (e ∘ shiftCollar u) b ⊆ openCollarBand e (b + d) := by
  rintro _ ⟨⟨a, t⟩, ⟨_, ht⟩, rfl⟩
  refine ⟨(a, t + u a), ⟨mem_univ _, ?_⟩, rfl⟩
  have h := hu a
  exact ⟨by linarith [ht.1, h.1], by linarith [ht.2, h.2]⟩

/-- Conversely the original buffered open band fits inside the recentered long band. -/
theorem openCollarBand_subset_comp_shift {d b : ℝ} (e : A × ℝ → X) (u : C(A, ℝ))
    (hu : ∀ a, u a ∈ Icc (-d) d) :
    openCollarBand e (b - d) ⊆ openCollarBand (e ∘ shiftCollar u) b := by
  rintro _ ⟨⟨a, t⟩, ⟨_, ht⟩, rfl⟩
  refine ⟨(a, t - u a), ⟨mem_univ _, ?_⟩, ?_⟩
  · have h := hu a
    exact ⟨by linarith [ht.1, h.2], by linarith [ht.2, h.1]⟩
  · change e (a, t - u a + u a) = e (a, t)
    rw [sub_add_cancel]

/-- For a smooth approximately axial potential, strict positivity of its axial
derivative on the bracket produces an actual level collar with controlled height. -/
theorem exists_level_shift_of_axial_deriv [TopologicalSpace X] [CompactSpace A] [T2Space A]
    (e : A × ℝ → X) (he : IsOpenEmbedding e) (f : X → ℝ) (hf : Continuous f)
    {d c : ℝ} (hd : 0 ≤ d) (hb : ∀ a, f (e (a, -d)) ≤ c ∧ c ≤ f (e (a, d)))
    (hder : ∀ a t, t ∈ Ioo (-d) d → 0 < deriv (fun s => f (e (a, s))) t) :
    ∃ u : C(A, ℝ), (∀ a, u a ∈ Icc (-d) d) ∧ IsOpenEmbedding (e ∘ shiftCollar u) ∧
      ∀ a, f ((e ∘ shiftCollar u) (a, 0)) = c := by
  have hc := hf.comp he.continuous
  have hm (a : A) : StrictMonoOn (fun t : ℝ => (f ∘ e) (a, t)) (Icc (-d) d) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      ((hc.comp (continuous_const.prodMk continuous_id)).continuousOn)
    simpa only [interior_Icc, Function.comp_def, id_eq] using hder a
  obtain ⟨u, hu⟩ := exists_continuous_level_height (f ∘ e) hc hd hb hm
  refine ⟨u, fun a => (hu a).1, he.comp (shiftCollar u).isOpenEmbedding, fun a => ?_⟩
  change f (e (a, 0 + u a)) = c
  simpa only [zero_add, Function.comp_apply] using (hu a).2

end BryantBlueprint.SphericalEnd
