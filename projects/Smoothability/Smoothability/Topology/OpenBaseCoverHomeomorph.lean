/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Sets.Opens

/-! # Gluing homeomorphisms over an open cover of an unchanged base

The local maps retain the original base and agree as maps to the original target.
These forward laws imply agreement of the inverses. Both global continuous maps
are glued on the actual inverse images of the base cover.
-/

public section
noncomputable section

open Set Topology

namespace Smoothability

variable {ι B E E' : Type*} [TopologicalSpace B] [TopologicalSpace E]
  [TopologicalSpace E']
  (p : C(E, B)) (q : C(E', B)) (U : ι → TopologicalSpace.Opens B)
  (H : ∀ i, (p ⁻¹' (U i : Set B)) ≃ₜ (q ⁻¹' (U i : Set B)))

/-- A local comparison over the original base also preserves that base in reverse. -/
theorem openBaseCover_symm_proj
    (hproj : ∀ i x, q (H i x).val = p x.val)
    (i : ι) (y : q ⁻¹' (U i : Set B)) :
    p ((H i).symm y).val = q y.val := by
  have hb := hproj i ((H i).symm y)
  rw [(H i).apply_symm_apply] at hb
  exact hb.symm

/-- Forward agreement over the same original base forces agreement of local inverses. -/
theorem openBaseCover_inverse_agree
    (hproj : ∀ i x, q (H i x).val = p x.val)
    (h : ∀ (i j) (x : E) (hi : p x ∈ U i) (hj : p x ∈ U j),
      (H i ⟨x, hi⟩).val = (H j ⟨x, hj⟩).val)
    (i j : ι) (y : E') (hi : q y ∈ U i) (hj : q y ∈ U j) :
    ((H i).symm ⟨y, hi⟩).val = ((H j).symm ⟨y, hj⟩).val := by
  let x := (H i).symm ⟨y, hi⟩
  have hx : p x.val = q y := openBaseCover_symm_proj p q U H hproj i ⟨y, hi⟩
  have hxj : p x.val ∈ U j := hx ▸ hj
  have hxy : H j ⟨x.val, hxj⟩ = ⟨y, hj⟩ := by
    apply Subtype.ext
    rw [← h i j x.val x.property hxj]
    exact congrArg Subtype.val ((H i).apply_symm_apply ⟨y, hi⟩)
  exact congrArg Subtype.val (((H j).symm_apply_apply ⟨x.val, hxj⟩).symm.trans
    (congrArg (H j).symm hxy))

/-- The inverse images of an open base cover cover by neighbourhoods. -/
theorem openBaseCover_preimage_nhds
    (hcover : ⋃ i, (U i : Set B) = univ) (x : E) :
    ∃ i, p ⁻¹' (U i : Set B) ∈ 𝓝 x := by
  obtain ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.mp hcover (p x)
  exact ⟨i, ((U i).isOpen.preimage p.continuous).mem_nhds hi⟩

variable
  (h : ∀ (i j) (x : E) (hi : p x ∈ U i) (hj : p x ∈ U j),
    (H i ⟨x, hi⟩).val = (H j ⟨x, hj⟩).val)
  (hcover : ⋃ i, (U i : Set B) = univ)

/-- Glue the forward maps over the original open base cover. -/
@[expose] def openBaseCoverMap : C(E, E') :=
  ContinuousMap.liftCover (fun i => p ⁻¹' (U i : Set B))
    (fun i => ⟨fun x => (H i x).val, continuous_subtype_val.comp (H i).continuous⟩)
    h (openBaseCover_preimage_nhds p U hcover)

/-- The glued continuous map agrees with each local map. -/
theorem openBaseCoverMap_apply (i : ι) (x : p ⁻¹' (U i : Set B)) :
    openBaseCoverMap p q U H h hcover x.val = (H i x).val :=
  ContinuousMap.liftCover_coe (S := fun i => p ⁻¹' (U i : Set B))
    (φ := fun i => ⟨fun x => (H i x).val, continuous_subtype_val.comp (H i).continuous⟩)
    (hφ := h) (hS := openBaseCover_preimage_nhds p U hcover) x

variable (hproj : ∀ i x, q (H i x).val = p x.val)

/-- Glue compatible local homeomorphisms over an arbitrary open cover of the
original base. Compatibility of the inverse maps is derived from the forward laws. -/
@[expose] def homeomorphOfOpenBaseCover : E ≃ₜ E' := by
  let F := openBaseCoverMap p q U H h hcover
  let G := openBaseCoverMap q p U (fun i => (H i).symm)
    (openBaseCover_inverse_agree p q U H hproj h) hcover
  have hF (i : ι) (x : p ⁻¹' (U i : Set B)) : F x.val = (H i x).val :=
    openBaseCoverMap_apply p q U H h hcover i x
  have hG (i : ι) (y : q ⁻¹' (U i : Set B)) : G y.val = ((H i).symm y).val :=
    openBaseCoverMap_apply q p U (fun i => (H i).symm)
      (openBaseCover_inverse_agree p q U H hproj h) hcover i y
  exact {
    toFun := F
    invFun := G
    left_inv := by
      intro x
      obtain ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.mp hcover (p x)
      rw [hF i ⟨x, hi⟩, hG i (H i ⟨x, hi⟩)]
      exact congrArg Subtype.val ((H i).symm_apply_apply ⟨x, hi⟩)
    right_inv := by
      intro y
      obtain ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.mp hcover (q y)
      rw [hG i ⟨y, hi⟩, hF i ((H i).symm ⟨y, hi⟩)]
      exact congrArg Subtype.val ((H i).apply_symm_apply ⟨y, hi⟩)
    continuous_toFun := F.continuous
    continuous_invFun := G.continuous }

/-- The global homeomorphism agrees with each specified original local map. -/
theorem homeomorphOfOpenBaseCover_apply (i : ι) (x : p ⁻¹' (U i : Set B)) :
    homeomorphOfOpenBaseCover p q U H h hcover hproj x.val = (H i x).val :=
  openBaseCoverMap_apply p q U H h hcover i x

/-- The global inverse agrees with each specified original local inverse. -/
theorem homeomorphOfOpenBaseCover_symm_apply (i : ι) (y : q ⁻¹' (U i : Set B)) :
    (homeomorphOfOpenBaseCover p q U H h hcover hproj).symm y.val =
      ((H i).symm y).val :=
  openBaseCoverMap_apply q p U (fun i => (H i).symm)
    (openBaseCover_inverse_agree p q U H hproj h) hcover i y

/-- The glued homeomorphism lies over the unchanged original base. -/
theorem homeomorphOfOpenBaseCover_proj (x : E) :
    q (homeomorphOfOpenBaseCover p q U H h hcover hproj x) = p x := by
  obtain ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.mp hcover (p x)
  rw [homeomorphOfOpenBaseCover_apply p q U H h hcover hproj i ⟨x, hi⟩]
  exact hproj i ⟨x, hi⟩

/-- The inverse glued homeomorphism also lies over the unchanged original base. -/
theorem homeomorphOfOpenBaseCover_symm_proj (y : E') :
    p ((homeomorphOfOpenBaseCover p q U H h hcover hproj).symm y) = q y := by
  have hb := homeomorphOfOpenBaseCover_proj p q U H h hcover hproj
    ((homeomorphOfOpenBaseCover p q U H h hcover hproj).symm y)
  rw [(homeomorphOfOpenBaseCover p q U H h hcover hproj).apply_symm_apply] at hb
  exact hb.symm

end Smoothability
