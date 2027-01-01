/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.GramSchmidtBundle
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Original bundle charts from a continuous orthonormal frame

A continuously varying orthonormal basis on an open set gives a linear
trivialization with the original total-space topology and the original model.
The fixed model equivalence only changes the model coordinates; the actual
orthonormal basis is allowed to vary with the base point.
-/

public section
noncomputable section

open Bundle Set

namespace Smoothability

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E]
  {ι : Type*} [Fintype ι]
  (U : TopologicalSpace.Opens B) (b : ∀ x : U, OrthonormalBasis ι ℝ (E x.val))
  (hb : ∀ i, Continuous (fun x : U => TotalSpace.mk' F x.val (b x i)))
  (m : F ≃L[ℝ] (ι → ℝ))

include hb in
/-- Coordinates against the given local orthonormal basis are continuous on the
actual inverse image of its base domain. -/
theorem continuous_orthonormalFrame_coordinates :
    Continuous (fun p : (π F E) ⁻¹' (U : Set B) =>
      (b ⟨p.val.proj, p.property⟩).toBasis.equivFun p.val.2) := by
  apply continuous_pi
  intro i
  have hp : Continuous (fun p : (π F E) ⁻¹' (U : Set B) =>
      (⟨p.val.proj, p.property⟩ : U)) :=
    ((FiberBundle.continuous_proj F E).comp continuous_subtype_val).subtype_mk _
  have hc := ((hb i).comp hp).inner_bundle
    (continuous_subtype_val : Continuous (fun p : (π F E) ⁻¹' (U : Set B) => p.val))
  simpa only [Module.Basis.equivFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply] using hc

include hb in
omit [IsContinuousRiemannianBundle F E] in
/-- Reconstruction from the actual local orthonormal coordinates is jointly continuous
in the original base and fibre coordinates. -/
theorem continuous_orthonormalFrame_vector :
    Continuous (fun p : U × F => TotalSpace.mk' F p.1.val
      ((b p.1).toBasis.equivFun.symm (m p.2))) := by
  classical
  have hs : Continuous (fun p : U × F => TotalSpace.mk' F p.1.val
      (∑ i, (m p.2) i • b p.1 i)) := by
    apply continuousOn_univ.mp
    exact continuousOn_finset_sum_bundle (𝕜 := ℝ) (F := F) Finset.univ
      (continuous_subtype_val.comp continuous_fst).continuousOn
      (fun i _ => continuousOn_smul_bundle
        ((continuous_apply i).comp (m.continuous.comp continuous_snd)).continuousOn
        ((hb i).comp continuous_fst).continuousOn)
  apply hs.congr
  intro p
  apply congrArg (TotalSpace.mk' F p.1.val)
  exact ((b p.1).toBasis.equivFun_symm_apply (m p.2)).symm

/-- A continuous orthonormal frame on an open base set gives a genuine linear chart
on the original total-space topology and with the original model fibre. -/
@[expose] def orthonormalFrameTrivialization : Trivialization F (π F E) := by
  classical
  exact {
    toFun := fun p => (p.proj, if hp : p.proj ∈ U then
      m.symm ((b ⟨p.proj, hp⟩).toBasis.equivFun p.2) else 0)
    invFun := fun p => TotalSpace.mk' F p.1 (if hp : p.1 ∈ U then
      (b ⟨p.1, hp⟩).toBasis.equivFun.symm (m p.2) else 0)
    source := (π F E) ⁻¹' (U : Set B)
    target := (U : Set B) ×ˢ (Set.univ : Set F)
    map_source' := fun _ hp => ⟨hp, Set.mem_univ _⟩
    map_target' := fun _ hp => hp.1
    left_inv' := by
      intro p hp
      rcases p with ⟨x, v⟩
      change x ∈ U at hp
      simp only [dite_eq_left hp, ContinuousLinearEquiv.apply_symm_apply,
        LinearEquiv.symm_apply_apply]
    right_inv' := by
      intro p hp
      rcases p with ⟨x, v⟩
      change x ∈ U ∧ v ∈ (Set.univ : Set F) at hp
      simp only [dite_eq_left hp.1, LinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    open_source := U.isOpen.preimage (FiberBundle.continuous_proj F E)
    open_target := U.isOpen.prod isOpen_univ
    continuousOn_toFun := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have hc := ((FiberBundle.continuous_proj F E).comp continuous_subtype_val).prodMk
        (m.symm.continuous.comp (continuous_orthonormalFrame_coordinates U b hb))
      apply hc.congr
      intro p
      have hp : p.val.proj ∈ U := p.property
      simp only [Set.domRestrict, dite_eq_left hp]
      rfl
    continuousOn_invFun := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have ht : Continuous (fun p : (U : Set B) ×ˢ (Set.univ : Set F) =>
          ((⟨p.val.1, p.property.1⟩ : U), p.val.2)) :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)
      apply ((continuous_orthonormalFrame_vector U b hb m).comp ht).congr
      intro p
      have hp : p.val.1 ∈ U := p.property.1
      simp only [Set.domRestrict, dite_eq_left hp]
      rfl
    baseSet := U
    open_baseSet := U.isOpen
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }

/-- The new original chart has exactly the prescribed open base domain. -/
@[simp] theorem orthonormalFrameTrivialization_baseSet :
    (orthonormalFrameTrivialization U b hb m).baseSet = (U : Set B) := rfl

/-- On its original domain the chart uses exactly the specified basis coordinates. -/
theorem orthonormalFrameTrivialization_apply (x : B) (hx : x ∈ U) (v : E x) :
    orthonormalFrameTrivialization U b hb m (TotalSpace.mk' F x v) =
      (x, m.symm ((b ⟨x, hx⟩).toBasis.equivFun v)) := by
  classical
  change (x, if _ : x ∈ U then _ else _) = _
  rw [dite_eq_left hx]

/-- The reconstructed chart is linear on each of the original fibres. -/
instance orthonormalFrameTrivialization_isLinear :
    (orthonormalFrameTrivialization U b hb m).IsLinear ℝ where
  linear x hx := by
    classical
    change x ∈ U at hx
    change IsLinearMap ℝ (fun v : E x =>
      if h : x ∈ U then m.symm ((b ⟨x, h⟩).toBasis.equivFun v) else 0)
    simp only [dite_eq_left hx]
    exact (((b ⟨x, hx⟩).toBasis.equivFun.trans m.symm.toLinearEquiv).toLinearMap).isLinear

/-- The chart's actual continuous fibre equivalence is the specified original basis map
followed by the inverse of the fixed model equivalence. -/
theorem orthonormalFrameTrivialization_continuousLinearEquivAt (x : B) (hx : x ∈ U) :
    ((orthonormalFrameTrivialization U b hb m).continuousLinearEquivAt ℝ x hx).toLinearEquiv =
      (b ⟨x, hx⟩).toBasis.equivFun.trans m.symm.toLinearEquiv := by
  apply LinearEquiv.ext
  intro v
  exact congrArg Prod.snd (orthonormalFrameTrivialization_apply U b hb m x hx v)

/-- After the fixed model conversion, the chart coordinates are exactly the original
orthonormal basis coordinates. -/
theorem orthonormalFrameTrivialization_model_coordinates (x : B) (hx : x ∈ U) :
    ((orthonormalFrameTrivialization U b hb m).continuousLinearEquivAt ℝ x hx).toLinearEquiv.trans
      m.toLinearEquiv = (b ⟨x, hx⟩).toBasis.equivFun := by
  apply LinearEquiv.ext
  intro v
  have hv := LinearEquiv.congr_fun
    (orthonormalFrameTrivialization_continuousLinearEquivAt U b hb m x hx) v
  change m ((orthonormalFrameTrivialization U b hb m).continuousLinearEquivAt ℝ x hx v) = _
  exact (congrArg m hv).trans (ContinuousLinearEquiv.apply_symm_apply m _)

/-- The inverse continuous fibre map is the actual sum of the supplied orthonormal frame vectors. -/
theorem orthonormalFrameTrivialization_continuousLinearEquivAt_symm_apply
    (x : B) (hx : x ∈ U) (w : F) :
    ((orthonormalFrameTrivialization U b hb m).continuousLinearEquivAt ℝ x hx).symm w =
      (b ⟨x, hx⟩).toBasis.equivFun.symm (m w) := by
  change (((orthonormalFrameTrivialization U b hb m).continuousLinearEquivAt
    ℝ x hx).toLinearEquiv).symm w = _
  rw [orthonormalFrameTrivialization_continuousLinearEquivAt]
  rfl

end Smoothability
