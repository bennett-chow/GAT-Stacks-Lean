/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.MicrobundlePullback
public import Smoothability.Topology.SectionNeighborhoodGerm

/-! # Pullback of actual section-neighborhood equivalences

The new total spaces are the literal fibre-product subtypes with their original
topologies. First construct a homeomorphism between the lifted open source and
target neighborhoods. The existing `ofHomeomorph` constructor then supplies a
section-neighborhood representative without an arbitrary nonempty assumption.

The original section retractions are needed only to define the pulled sections.
Germ equality and composition are preserved on actual lifted neighborhoods; no
identity of unrelated outside-source totalizations is asserted.
-/

public section
noncomputable section

open Set TopologicalSpace Topology

namespace Smoothability.SectionNeighborhoodEquiv

variable {A B X Y Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {iX : C(B, X)} {pX : C(X, B)} {iY : C(B, Y)} {pY : C(Y, B)}
  {iZ : C(B, Z)} {pZ : C(Z, B)}
  (e : SectionNeighborhoodEquiv iX pX iY pY) (f : C(A, B))

/-- The actual lifted open source in the original fibre-product subtype. -/
@[expose] def pullbackSource : Opens (MicrobundlePullback.Space f pX) :=
  ⟨(MicrobundlePullback.lift f pX) ⁻¹' e.chart.source,
    e.chart.open_source.preimage (MicrobundlePullback.lift f pX).continuous⟩

/-- The actual lifted open target in the original fibre-product subtype. -/
@[expose] def pullbackTarget : Opens (MicrobundlePullback.Space f pY) :=
  ⟨(MicrobundlePullback.lift f pY) ⁻¹' e.chart.target,
    e.chart.open_target.preimage (MicrobundlePullback.lift f pY).continuous⟩

/-- The original neighborhood map pulled back on its genuine open domain.
Fibre-product membership follows from its original projection equation. -/
@[expose] def pullbackHomeomorph : e.pullbackSource f ≃ₜ e.pullbackTarget f where
  toFun z :=
    ⟨⟨(z.val.val.1, e.chart z.val.val.2),
      z.val.property.trans (e.map_projection z.val.val.2 z.property).symm⟩,
      e.chart.map_source z.property⟩
  invFun z :=
    ⟨⟨(z.val.val.1, e.chart.symm z.val.val.2),
      z.val.property.trans (e.symm_map_projection z.val.val.2 z.property).symm⟩,
      e.chart.map_target z.property⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (e.chart.left_inv z.property)
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (e.chart.right_inv z.property)
  continuous_toFun := by
    have hc : Continuous fun z : e.pullbackSource f => e.chart z.val.val.2 :=
      e.chart.continuousOn.comp_continuous
        ((MicrobundlePullback.lift f pX).continuous.comp continuous_subtype_val)
        (fun z => z.property)
    have hp : Continuous fun z : e.pullbackSource f => z.val.val.1 :=
      (MicrobundlePullback.projection f pX).continuous.comp continuous_subtype_val
    exact ((hp.prodMk hc).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have hc : Continuous fun z : e.pullbackTarget f => e.chart.symm z.val.val.2 :=
      e.chart.continuousOn_symm.comp_continuous
        ((MicrobundlePullback.lift f pY).continuous.comp continuous_subtype_val)
        (fun z => z.property)
    have hp : Continuous fun z : e.pullbackTarget f => z.val.val.1 :=
      (MicrobundlePullback.projection f pY).continuous.comp continuous_subtype_val
    exact ((hp.prodMk hc).subtype_mk _).subtype_mk _

/-- The neighborhood homeomorphism retains the base and uses the original map. -/
theorem pullbackHomeomorph_apply_val (z : e.pullbackSource f) :
    (e.pullbackHomeomorph f z).val.val = (z.val.val.1, e.chart z.val.val.2) := rfl

/-- Its actual inverse retains the base and uses the original inverse map. -/
theorem pullbackHomeomorph_symm_apply_val (z : e.pullbackTarget f) :
    ((e.pullbackHomeomorph f).symm z).val.val =
      (z.val.val.1, e.chart.symm z.val.val.2) := rfl

/-- The lifted source contains the complete actual pulled source section. -/
theorem pullbackSource_section (hiX : ∀ b, pX (iX b) = b) (a : A) :
    MicrobundlePullback.sectionMap f iX pX hiX a ∈ e.pullbackSource f :=
  e.source_section (f a)

/-- The lifted target contains the complete actual pulled target section. -/
theorem pullbackTarget_section (hiY : ∀ b, pY (iY b) = b) (a : A) :
    MicrobundlePullback.sectionMap f iY pY hiY a ∈ e.pullbackTarget f :=
  e.target_section (f a)

/-- The genuine pulled neighborhood homeomorphism preserves the given pulled sections. -/
theorem pullbackHomeomorph_section (hiX : ∀ b, pX (iX b) = b)
    (hiY : ∀ b, pY (iY b) = b) (a : A) :
    (e.pullbackHomeomorph f
      ⟨MicrobundlePullback.sectionMap f iX pX hiX a, e.pullbackSource_section f hiX a⟩).val =
        MicrobundlePullback.sectionMap f iY pY hiY a := by
  apply Subtype.ext
  exact Prod.ext rfl (e.map_section (f a))

/-- The genuine pulled neighborhood homeomorphism preserves the actual new projection. -/
theorem pullbackHomeomorph_projection (z : e.pullbackSource f) :
    MicrobundlePullback.projection f pY (e.pullbackHomeomorph f z).val =
      MicrobundlePullback.projection f pX z.val := rfl

/-- Pull back an original section-neighborhood equivalence along a continuous base map. -/
@[expose] def pullback (hiX : ∀ b, pX (iX b) = b) (hiY : ∀ b, pY (iY b) = b) :
    SectionNeighborhoodEquiv
      (MicrobundlePullback.sectionMap f iX pX hiX) (MicrobundlePullback.projection f pX)
      (MicrobundlePullback.sectionMap f iY pY hiY) (MicrobundlePullback.projection f pY) :=
  ofHomeomorph (e.pullbackSource f) (e.pullbackTarget f) (e.pullbackHomeomorph f)
    (e.pullbackSource_section f hiX) (e.pullbackTarget_section f hiY)
    (e.pullbackHomeomorph_section f hiX hiY) (e.pullbackHomeomorph_projection f)

/-- The actual pulled source is exactly the preimage of the original source. -/
theorem pullback_source (hiX : ∀ b, pX (iX b) = b) (hiY : ∀ b, pY (iY b) = b) :
    (e.pullback f hiX hiY).chart.source =
      (MicrobundlePullback.lift f pX) ⁻¹' e.chart.source := rfl

/-- The actual pulled target is exactly the preimage of the original target. -/
theorem pullback_target (hiX : ∀ b, pX (iX b) = b) (hiY : ∀ b, pY (iY b) = b) :
    (e.pullback f hiX hiY).chart.target =
      (MicrobundlePullback.lift f pY) ⁻¹' e.chart.target := rfl

/-- On its actual source, the representative sends `(a,x)` to `(a,e(x))`. -/
theorem pullback_apply_val (hiX : ∀ b, pX (iX b) = b) (hiY : ∀ b, pY (iY b) = b)
    (z : MicrobundlePullback.Space f pX) (hz : z.val.2 ∈ e.chart.source) :
    ((e.pullback f hiX hiY).chart z).val = (z.val.1, e.chart z.val.2) := by
  exact congrArg Subtype.val
    (ofHomeomorph_apply (e.pullbackSource f) (e.pullbackTarget f) (e.pullbackHomeomorph f)
      (e.pullbackSource_section f hiX) (e.pullbackTarget_section f hiY)
      (e.pullbackHomeomorph_section f hiX hiY) (e.pullbackHomeomorph_projection f) z hz)

/-- The actual source projection is retained on the whole pulled source neighborhood. -/
theorem pullback_apply_projection (hiX : ∀ b, pX (iX b) = b)
    (hiY : ∀ b, pY (iY b) = b) (z : MicrobundlePullback.Space f pX)
    (hz : z.val.2 ∈ e.chart.source) :
    MicrobundlePullback.projection f pY ((e.pullback f hiX hiY).chart z) =
      MicrobundlePullback.projection f pX z :=
  congrArg Prod.fst (e.pullback_apply_val f hiX hiY z hz)

/-- On the actual target, the inverse representative uses the original inverse map. -/
theorem pullback_symm_apply_val (hiX : ∀ b, pX (iX b) = b)
    (hiY : ∀ b, pY (iY b) = b) (z : MicrobundlePullback.Space f pY)
    (hz : z.val.2 ∈ e.chart.target) :
    ((e.pullback f hiX hiY).chart.symm z).val = (z.val.1, e.chart.symm z.val.2) := by
  let x : e.pullbackSource f := (e.pullbackHomeomorph f).symm ⟨z, hz⟩
  have hforward : (e.pullback f hiX hiY).chart x.val = z := by
    have h := ofHomeomorph_apply (e.pullbackSource f) (e.pullbackTarget f)
      (e.pullbackHomeomorph f) (e.pullbackSource_section f hiX)
      (e.pullbackTarget_section f hiY) (e.pullbackHomeomorph_section f hiX hiY)
      (e.pullbackHomeomorph_projection f) x.val x.property
    exact h.trans (congrArg Subtype.val
      ((e.pullbackHomeomorph f).apply_symm_apply ⟨z, hz⟩))
  have hinverse := congrArg (e.pullback f hiX hiY).chart.symm hforward
  rw [(e.pullback f hiX hiY).chart.left_inv x.property] at hinverse
  exact (congrArg Subtype.val hinverse).symm

/-- Agreement near the entire original section pulls back to agreement on its actual
lifted open neighborhood, without injectivity or surjectivity of the base map. -/
theorem GermEq.pullback {e d : SectionNeighborhoodEquiv iX pX iY pY} (h : GermEq e d)
    (f : C(A, B)) (hiX : ∀ b, pX (iX b) = b) (hiY : ∀ b, pY (iY b) = b) :
    GermEq (e.pullback f hiX hiY) (d.pullback f hiX hiY) := by
  obtain ⟨U, hsection, hsource, heq⟩ := h
  refine ⟨⟨(MicrobundlePullback.lift f pX) ⁻¹' (U : Set X),
    U.isOpen.preimage (MicrobundlePullback.lift f pX).continuous⟩, ?_, ?_, ?_⟩
  · intro a
    exact hsection (f a)
  · intro z hz
    exact hsource hz
  · intro z hz
    apply Subtype.ext
    exact (e.pullback_apply_val f hiX hiY z (hsource hz).1).trans
      ((congrArg (fun y : Y => (z.val.1, y)) (heq hz)).trans
        (d.pullback_apply_val f hiX hiY z (hsource hz).2).symm)

/-- Pullback preserves identity up to the actual section-germ relation. -/
theorem pullback_refl_germ (i : C(B, X)) (p : C(X, B)) (f : C(A, B))
    (hi : ∀ b, p (i b) = b) :
    GermEq ((refl i p).pullback f hi hi)
      (refl (MicrobundlePullback.sectionMap f i p hi) (MicrobundlePullback.projection f p)) := by
  apply germEq_of_eqOn_source_inter
  intro z hz
  apply Subtype.ext
  exact (refl i p).pullback_apply_val f hi hi z hz.1

/-- Pullback preserves inversion on an actual common target neighborhood. -/
theorem pullback_symm_germ (hiX : ∀ b, pX (iX b) = b)
    (hiY : ∀ b, pY (iY b) = b) :
    GermEq (e.symm.pullback f hiY hiX) (e.pullback f hiX hiY).symm := by
  apply germEq_of_eqOn_source_inter
  intro z hz
  apply Subtype.ext
  exact (e.symm.pullback_apply_val f hiY hiX z hz.1).trans
    (e.pullback_symm_apply_val f hiX hiY z hz.2).symm

/-- Pulling back a composite agrees with composing the pulled maps on their actual
compatible source neighborhoods. The conclusion concerns germs, not outside values. -/
theorem pullback_trans_germ (d : SectionNeighborhoodEquiv iY pY iZ pZ)
    (hiX : ∀ b, pX (iX b) = b) (hiY : ∀ b, pY (iY b) = b)
    (hiZ : ∀ b, pZ (iZ b) = b) :
    GermEq ((e.trans d).pullback f hiX hiZ)
      ((e.pullback f hiX hiY).trans (d.pullback f hiY hiZ)) := by
  apply germEq_of_eqOn_source_inter
  intro z hz
  have hleft : z.val.2 ∈ (e.trans d).chart.source := hz.1
  have hright : z ∈ (e.pullback f hiX hiY).chart.source ∧
      (e.pullback f hiX hiY).chart z ∈ (d.pullback f hiY hiZ).chart.source := hz.2
  have he := e.pullback_apply_val f hiX hiY z hright.1
  have hd := d.pullback_apply_val f hiY hiZ ((e.pullback f hiX hiY).chart z) hright.2
  apply Subtype.ext
  calc
    (((e.trans d).pullback f hiX hiZ).chart z).val =
        (z.val.1, d.chart (e.chart z.val.2)) :=
      (e.trans d).pullback_apply_val f hiX hiZ z hleft
    _ = (((e.pullback f hiX hiY).chart z).val.1,
        d.chart ((e.pullback f hiX hiY).chart z).val.2) := by rw [he]
    _ = (((e.pullback f hiX hiY).trans (d.pullback f hiY hiZ)).chart z).val := hd.symm

end Smoothability.SectionNeighborhoodEquiv
