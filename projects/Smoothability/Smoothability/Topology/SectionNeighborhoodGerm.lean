/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.MicrobundleNeighborhoodEquiv
public import Mathlib.Topology.NhdsSet

/-! # Equality of section-neighborhood germs

Representatives agree as germs when they agree on an actual common open
neighborhood of the entire original section. Unlike
`OpenPartialHomeomorph.EqOnSource`, this does not require their entire sources
to be equal. The relation is identified with eventual equality in the existing
neighborhood filter of the section's range.

Inversion and composition descend to this relation by explicit open-neighborhood
shrinking. Unit, inverse and associativity laws are stated only for germs; no
equality of totalized records outside their actual domains is asserted. This
module does not construct a quotient or any stable classification space.
-/

public section
noncomputable section

open Set Filter TopologicalSpace Topology

namespace Smoothability.SectionNeighborhoodEquiv

variable {B X Y Z W : Type*} [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
  {iX : C(B, X)} {pX : C(X, B)} {iY : C(B, Y)} {pY : C(Y, B)}
  {iZ : C(B, Z)} {pZ : C(Z, B)} {iW : C(B, W)} {pW : C(W, B)}

/-- Equality on some actual open neighborhood of the whole fixed source section,
contained in both actual sources. The totalized values outside that neighborhood
do not enter the relation. -/
@[expose] def GermEq (e d : SectionNeighborhoodEquiv iX pX iY pY) : Prop :=
  ∃ U : Opens X, (∀ b, iX b ∈ U) ∧
    (U : Set X) ⊆ e.chart.source ∩ d.chart.source ∧ EqOn e.chart d.chart U

/-- The explicit neighborhood relation agrees with the existing neighborhood-filter
notion of eventual equality along the entire range of the original section. -/
theorem germEq_iff_eventuallyEq (e d : SectionNeighborhoodEquiv iX pX iY pY) :
    GermEq e d ↔ e.chart =ᶠ[𝓝ˢ (range iX)] d.chart := by
  constructor
  · rintro ⟨U, hU, _, heq⟩
    apply mem_nhdsSet_iff_exists.mpr
    refine ⟨U, U.isOpen, ?_, ?_⟩
    · rintro x ⟨b, rfl⟩
      exact hU b
    · intro x hx
      exact heq hx
  · intro h
    obtain ⟨U, hU, hsection, heq⟩ := mem_nhdsSet_iff_exists.mp h
    refine ⟨⟨U ∩ (e.chart.source ∩ d.chart.source),
      hU.inter (e.chart.open_source.inter d.chart.open_source)⟩, ?_, ?_, ?_⟩
    · intro b
      exact ⟨hsection ⟨b, rfl⟩, e.source_section b, d.source_section b⟩
    · intro x hx
      exact hx.2
    · intro x hx
      exact heq hx.1

namespace GermEq

/-- A representative agrees with itself near its entire original section. -/
theorem refl (e : SectionNeighborhoodEquiv iX pX iY pY) : GermEq e e :=
  ⟨e.source, e.source_section, fun _ hx => ⟨hx, hx⟩, fun _ _ => rfl⟩

/-- Equality of section germs is symmetric. -/
theorem symm {e d : SectionNeighborhoodEquiv iX pX iY pY} (h : GermEq e d) : GermEq d e := by
  obtain ⟨U, hsection, hsource, heq⟩ := h
  exact ⟨U, hsection, fun _ hx => ⟨(hsource hx).2, (hsource hx).1⟩,
    fun _ hx => (heq hx).symm⟩

/-- Transitivity uses the actual intersection of the two common section neighborhoods. -/
theorem trans {e d f : SectionNeighborhoodEquiv iX pX iY pY}
    (hed : GermEq e d) (hdf : GermEq d f) : GermEq e f := by
  obtain ⟨U, hUsection, hUsource, hUeq⟩ := hed
  obtain ⟨V, hVsection, hVsource, hVeq⟩ := hdf
  refine ⟨U ⊓ V, fun b => ⟨hUsection b, hVsection b⟩, ?_, ?_⟩
  · intro x hx
    exact ⟨(hUsource hx.1).1, (hVsource hx.2).2⟩
  · intro x hx
    exact (hUeq hx.1).trans (hVeq hx.2)

/-- Inverse maps agree on the actual target neighborhood
`e.target ∩ e.symm ⁻¹' U`, where `U` is their common original source neighborhood. -/
theorem symm_congr {e d : SectionNeighborhoodEquiv iX pX iY pY}
    (h : GermEq e d) : GermEq e.symm d.symm := by
  obtain ⟨U, hsection, hsource, heq⟩ := h
  refine ⟨⟨e.chart.target ∩ e.chart.symm ⁻¹' (U : Set X),
    e.chart.isOpen_inter_preimage_symm U.isOpen⟩, ?_, ?_, ?_⟩
  · intro b
    refine ⟨e.target_section b, ?_⟩
    change e.chart.symm (iY b) ∈ U
    rw [e.symm_map_section b]
    exact hsection b
  · intro y hy
    have hx : e.chart.symm y ∈ d.chart.source := (hsource hy.2).2
    have hdy : d.chart (e.chart.symm y) = y :=
      (heq hy.2).symm.trans (e.chart.right_inv hy.1)
    exact ⟨hy.1, hdy ▸ d.chart.map_source hx⟩
  · intro y hy
    have hx : e.chart.symm y ∈ d.chart.source := (hsource hy.2).2
    have hdy : d.chart (e.chart.symm y) = y :=
      (heq hy.2).symm.trans (e.chart.right_inv hy.1)
    have hi := congrArg d.chart.symm hdy
    rw [d.chart.left_inv hx] at hi
    exact hi

/-- Compositions agree after pulling the second agreement neighborhood back
through the actual first map and intersecting with the first agreement neighborhood. -/
theorem trans_congr {e d : SectionNeighborhoodEquiv iX pX iY pY}
    {f g : SectionNeighborhoodEquiv iY pY iZ pZ}
    (hed : GermEq e d) (hfg : GermEq f g) : GermEq (e.trans f) (d.trans g) := by
  obtain ⟨U, hUsection, hUsource, hUeq⟩ := hed
  obtain ⟨V, hVsection, hVsource, hVeq⟩ := hfg
  refine ⟨⟨(U : Set X) ∩ (e.chart.source ∩ e.chart ⁻¹' (V : Set Y)),
    U.isOpen.inter (e.chart.isOpen_inter_preimage V.isOpen)⟩, ?_, ?_, ?_⟩
  · intro b
    refine ⟨hUsection b, e.source_section b, ?_⟩
    change e.chart (iX b) ∈ V
    rw [e.map_section b]
    exact hVsection b
  · intro x hx
    have hxd := (hUsource hx.1).2
    have hy := hVsource hx.2.2
    have heq := hUeq hx.1
    change (x ∈ e.chart.source ∧ e.chart x ∈ f.chart.source) ∧
      (x ∈ d.chart.source ∧ d.chart x ∈ g.chart.source)
    exact ⟨⟨hx.2.1, hy.1⟩, hxd, heq ▸ hy.2⟩
  · intro x hx
    exact (hVeq hx.2.2).trans (congrArg g.chart (hUeq hx.1))

end GermEq

/-- The actual common-section-neighborhood equivalence relation on representatives. -/
instance germSetoid : Setoid (SectionNeighborhoodEquiv iX pX iY pY) where
  r := GermEq
  iseqv := ⟨GermEq.refl, GermEq.symm, GermEq.trans⟩

/-- Agreement on the common source already supplies a common open section neighborhood. -/
theorem germEq_of_eqOn_source_inter (e d : SectionNeighborhoodEquiv iX pX iY pY)
    (h : EqOn e.chart d.chart (e.chart.source ∩ d.chart.source)) : GermEq e d :=
  ⟨e.source ⊓ d.source, fun b => ⟨e.source_section b, d.source_section b⟩,
    fun _ hx => hx, h⟩

/-- The stronger library relation, which fixes the entire source, implies section-germ equality. -/
theorem germEq_of_eqOnSource (e d : SectionNeighborhoodEquiv iX pX iY pY)
    (h : OpenPartialHomeomorph.EqOnSource e.chart d.chart) : GermEq e d := by
  apply germEq_of_eqOn_source_inter
  intro x hx
  exact h.eqOn hx.1

/-- The original identity is a left unit up to equality of section germs. -/
theorem refl_trans_germ (e : SectionNeighborhoodEquiv iX pX iY pY) :
    GermEq ((SectionNeighborhoodEquiv.refl iX pX).trans e) e := by
  apply germEq_of_eqOn_source_inter
  intro x _
  rfl

/-- The original identity is a right unit up to equality of section germs. -/
theorem trans_refl_germ (e : SectionNeighborhoodEquiv iX pX iY pY) :
    GermEq (e.trans (SectionNeighborhoodEquiv.refl iY pY)) e := by
  apply germEq_of_eqOn_source_inter
  intro x _
  rfl

/-- Composition is associative up to equality on an actual common section neighborhood. -/
theorem trans_assoc_germ (e : SectionNeighborhoodEquiv iX pX iY pY)
    (f : SectionNeighborhoodEquiv iY pY iZ pZ) (g : SectionNeighborhoodEquiv iZ pZ iW pW) :
    GermEq ((e.trans f).trans g) (e.trans (f.trans g)) := by
  apply germEq_of_eqOn_source_inter
  intro x _
  rfl

/-- A map followed by its actual inverse is the identity germ on the original source space. -/
theorem trans_symm_germ (e : SectionNeighborhoodEquiv iX pX iY pY) :
    GermEq (e.trans e.symm) (SectionNeighborhoodEquiv.refl iX pX) := by
  refine ⟨e.source, e.source_section, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨hx, e.chart.map_source hx⟩, trivial⟩
  · intro x hx
    exact e.chart.left_inv hx

/-- The actual inverse followed by its map is the identity germ on the original target space. -/
theorem symm_trans_germ (e : SectionNeighborhoodEquiv iX pX iY pY) :
    GermEq (e.symm.trans e) (SectionNeighborhoodEquiv.refl iY pY) := by
  refine ⟨e.target, e.target_section, ?_, ?_⟩
  · intro y hy
    exact ⟨⟨hy, e.chart.map_target hy⟩, trivial⟩
  · intro y hy
    exact e.chart.right_inv hy

/-- Inverting twice preserves the original section germ. -/
theorem symm_symm_germ (e : SectionNeighborhoodEquiv iX pX iY pY) :
    GermEq e.symm.symm e := by
  apply germEq_of_eqOn_source_inter
  intro x _
  rfl

/-- Inverting a composite reverses its order up to equality of actual section germs. -/
theorem trans_symm_reverse_germ (e : SectionNeighborhoodEquiv iX pX iY pY)
    (f : SectionNeighborhoodEquiv iY pY iZ pZ) :
    GermEq (e.trans f).symm (f.symm.trans e.symm) := by
  apply germEq_of_eqOn_source_inter
  intro z _
  rfl

end Smoothability.SectionNeighborhoodEquiv
