/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SectionNeighborhoodGerm
public import Smoothability.Topology.ProductMicrobundle

/-! # Original microbundle chart restrictions and transition germs

Restriction in the base retains the full model target because it restricts
only the first coordinate. A transition between two charts is defined on
the actual inverse image of the other chart's source. Its source is not
assumed to be the full model product. The original chart composites give
section-neighborhood equivalences, with cocycle laws at the germ level.
-/

public section
noncomputable section

open Set TopologicalSpace Topology

namespace Smoothability.TopologicalMicrobundleChart

variable {F B X : Type*} [TopologicalSpace F] [Zero F]
  [TopologicalSpace B] [TopologicalSpace X]
  {i : C(B, X)} {p : C(X, B)}

/-- Restrict an actual microbundle chart to an open subset of its base.
Only the base coordinate is restricted, so the whole model fibre survives. -/
@[expose] def restrictBase (c : TopologicalMicrobundleChart F i p)
    (U : Opens B) (hU : U ≤ c.baseSet) : TopologicalMicrobundleChart F i p where
  baseSet := U
  chart := c.chart.trans (OpenPartialHomeomorph.ofSet
    ((U : Set B) ×ˢ (univ : Set F)) (U.isOpen.prod isOpen_univ))
  target_eq := by
    ext z
    change (z ∈ (U : Set B) ×ˢ (univ : Set F) ∧ z ∈ c.chart.target) ↔
      z ∈ (U : Set B) ×ˢ (univ : Set F)
    constructor
    · exact fun hz => hz.1
    · intro hz
      refine ⟨hz, ?_⟩
      rw [c.target_eq]
      exact ⟨hU hz.1, trivial⟩
  section_mem_source := by
    intro b hb
    change i b ∈ c.chart.source ∧ c.chart (i b) ∈ (U : Set B) ×ˢ (univ : Set F)
    refine ⟨c.section_mem_source b (hU hb), ?_⟩
    rw [c.chart_section b (hU hb)]
    exact ⟨hb, trivial⟩
  chart_section := fun b hb => c.chart_section b (hU hb)
  chart_fst := fun x hx => c.chart_fst x hx.1

/-- Base restriction retains exactly the chosen open base. -/
theorem restrictBase_baseSet (c : TopologicalMicrobundleChart F i p)
    (U : Opens B) (hU : U ≤ c.baseSet) : (c.restrictBase U hU).baseSet = U := rfl

/-- The restricted source uses the ORIGINAL projection, intersected with the
original actual chart source. -/
theorem restrictBase_source (c : TopologicalMicrobundleChart F i p)
    (U : Opens B) (hU : U ≤ c.baseSet) :
    (c.restrictBase U hU).chart.source = c.chart.source ∩ p ⁻¹' (U : Set B) := by
  ext x
  change (x ∈ c.chart.source ∧ c.chart x ∈ (U : Set B) ×ˢ (univ : Set F)) ↔
    (x ∈ c.chart.source ∧ p x ∈ U)
  constructor
  · intro hx
    exact ⟨hx.1, (c.chart_fst x hx.1) ▸ hx.2.1⟩
  · intro hx
    refine ⟨hx.1, ?_, trivial⟩
    rw [c.chart_fst x hx.1]
    exact hx.2

/-- The full-model target is proved for the actual restricted chart. -/
theorem restrictBase_target (c : TopologicalMicrobundleChart F i p)
    (U : Opens B) (hU : U ≤ c.baseSet) :
    (c.restrictBase U hU).chart.target = (U : Set B) ×ˢ (univ : Set F) :=
  (c.restrictBase U hU).target_eq

/-- Base restriction keeps the original forward coordinate function. -/
theorem restrictBase_apply (c : TopologicalMicrobundleChart F i p)
    (U : Opens B) (hU : U ≤ c.baseSet) (x : X) :
    (c.restrictBase U hU).chart x = c.chart x := rfl

/-- Base restriction keeps the original inverse coordinate function. -/
theorem restrictBase_symm_apply (c : TopologicalMicrobundleChart F i p)
    (U : Opens B) (hU : U ≤ c.baseSet) (z : B × F) :
    (c.restrictBase U hU).chart.symm z = c.chart.symm z := rfl

/-- The actual continuous inverse chart on a smaller full-model base product.
The original chart homeomorphism supplies joint continuity without a
nonempty-base or compactness assumption. -/
@[expose] def inverseOnBase (c : TopologicalMicrobundleChart F i p)
    (U : Opens B) (hU : U ≤ c.baseSet) : C(U × F, X) where
  toFun z := (c.homeomorph.symm (⟨z.1.val, hU z.1.property⟩, z.2)).val
  continuous_toFun := continuous_subtype_val.comp (c.homeomorph.symm.continuous.comp
    (((continuous_subtype_val.comp continuous_fst).subtype_mk
      (fun z : U × F => hU z.1.property)).prodMk continuous_snd))

/-- This continuous map is exactly the original inverse chart. -/
theorem inverseOnBase_apply (c : TopologicalMicrobundleChart F i p)
    (U : Opens B) (hU : U ≤ c.baseSet) (z : U × F) :
    c.inverseOnBase U hU z = c.chart.symm (z.1.val, z.2) := rfl

/-- The inverse-chart image lies in its original actual source. -/
theorem inverseOnBase_mem_source (c : TopologicalMicrobundleChart F i p)
    (U : Opens B) (hU : U ≤ c.baseSet) (z : U × F) :
    c.inverseOnBase U hU z ∈ c.chart.source :=
  (c.homeomorph.symm (⟨z.1.val, hU z.1.property⟩, z.2)).property

/-- The original projection of the inverse-chart point is its original base coordinate. -/
theorem projection_inverseOnBase (c : TopologicalMicrobundleChart F i p)
    (U : Opens B) (hU : U ≤ c.baseSet) (z : U × F) :
    p (c.inverseOnBase U hU z) = z.1.val :=
  c.projection_homeomorph_symm ⟨z.1.val, hU z.1.property⟩ z.2

/-- Zero in the smaller product is sent to the SAME original section. -/
theorem inverseOnBase_zero (c : TopologicalMicrobundleChart F i p)
    (U : Opens B) (hU : U ≤ c.baseSet) (b : U) :
    c.inverseOnBase U hU (b, 0) = i b.val :=
  c.homeomorph_symm_zero ⟨b.val, hU b.property⟩

/-- Applying the original chart after its restricted inverse recovers every coordinate. -/
theorem chart_inverseOnBase (c : TopologicalMicrobundleChart F i p)
    (U : Opens B) (hU : U ≤ c.baseSet) (z : U × F) :
    c.chart (c.inverseOnBase U hU z) = (z.1.val, z.2) := by
  rw [c.inverseOnBase_apply]
  apply c.chart.right_inv
  rw [c.target_eq]
  exact ⟨hU z.1.property, trivial⟩

/-- A valid original chart point is recovered from its fibre coordinate and
its known original base point. Domain membership is retained explicitly. -/
theorem inverseOnBase_coordinates (c : TopologicalMicrobundleChart F i p)
    (U : Opens B) (hU : U ≤ c.baseSet) (b : U) (x : X)
    (hx : x ∈ c.chart.source) (hpx : p x = b.val) :
    c.inverseOnBase U hU (b, (c.chart x).2) = x := by
  rw [c.inverseOnBase_apply]
  have hc : (b.val, (c.chart x).2) = c.chart x :=
    Prod.ext ((c.chart_fst x hx).trans hpx).symm rfl
  rw [hc, c.chart.left_inv hx]

variable (c d : TopologicalMicrobundleChart F i p)
  (U : Opens B) (hc : U ≤ c.baseSet) (hd : U ≤ d.baseSet)

/-- The actual transition between original coordinate products, defined
precisely where the inverse of the first chart lies in the second source. -/
@[expose] def transitionChart : OpenPartialHomeomorph (U × F) (U × F) where
  toFun z := (z.1, (d.chart (c.inverseOnBase U hc z)).2)
  invFun z := (z.1, (c.chart (d.inverseOnBase U hd z)).2)
  source := (c.inverseOnBase U hc) ⁻¹' d.chart.source
  target := (d.inverseOnBase U hd) ⁻¹' c.chart.source
  map_source' := by
    intro z hz
    change d.inverseOnBase U hd (z.1, (d.chart (c.inverseOnBase U hc z)).2) ∈ c.chart.source
    rw [d.inverseOnBase_coordinates U hd z.1 _ hz (c.projection_inverseOnBase U hc z)]
    exact c.inverseOnBase_mem_source U hc z
  map_target' := by
    intro z hz
    change c.inverseOnBase U hc (z.1, (c.chart (d.inverseOnBase U hd z)).2) ∈ d.chart.source
    rw [c.inverseOnBase_coordinates U hc z.1 _ hz (d.projection_inverseOnBase U hd z)]
    exact d.inverseOnBase_mem_source U hd z
  left_inv' := by
    intro z hz
    change (z.1, (c.chart (d.inverseOnBase U hd
      (z.1, (d.chart (c.inverseOnBase U hc z)).2))).2) = z
    rw [d.inverseOnBase_coordinates U hd z.1 _ hz (c.projection_inverseOnBase U hc z),
      c.chart_inverseOnBase U hc z]
  right_inv' := by
    intro z hz
    change (z.1, (d.chart (c.inverseOnBase U hc
      (z.1, (c.chart (d.inverseOnBase U hd z)).2))).2) = z
    rw [c.inverseOnBase_coordinates U hc z.1 _ hz (d.projection_inverseOnBase U hd z),
      d.chart_inverseOnBase U hd z]
  open_source := d.chart.open_source.preimage (c.inverseOnBase U hc).continuous
  open_target := c.chart.open_source.preimage (d.inverseOnBase U hd).continuous
  continuousOn_toFun := continuous_fst.continuousOn.prodMk
    ((d.chart.continuousOn.comp (c.inverseOnBase U hc).continuous.continuousOn
      (fun _ hz => hz)).snd)
  continuousOn_invFun := continuous_fst.continuousOn.prodMk
    ((c.chart.continuousOn.comp (d.inverseOnBase U hd).continuous.continuousOn
      (fun _ hz => hz)).snd)

/-- The original transition is an equivalence near the whole zero section
of the common base, with the original first projection on both sides. -/
@[expose] def transitionOn :
    SectionNeighborhoodEquiv (productZeroSectionMap U F) (productProjectionMap U F)
      (productZeroSectionMap U F) (productProjectionMap U F) where
  chart := c.transitionChart d U hc hd
  source_section := by
    intro b
    change c.inverseOnBase U hc (b, 0) ∈ d.chart.source
    rw [c.inverseOnBase_zero U hc b]
    exact d.section_mem_source b.val (hd b.property)
  target_section := by
    intro b
    change d.inverseOnBase U hd (b, 0) ∈ c.chart.source
    rw [d.inverseOnBase_zero U hd b]
    exact c.section_mem_source b.val (hc b.property)
  map_section := by
    intro b
    change (b, (d.chart (c.inverseOnBase U hc (b, 0))).2) = (b, 0)
    rw [c.inverseOnBase_zero U hc b, d.chart_section b.val (hd b.property)]
  map_projection := fun _ _ => rfl

/-- The actual source is the inverse image of the second original source. -/
theorem transitionOn_source :
    (c.transitionOn d U hc hd).chart.source =
      (c.inverseOnBase U hc) ⁻¹' d.chart.source := rfl

/-- The actual target is the corresponding inverse image in reverse coordinates. -/
theorem transitionOn_target :
    (c.transitionOn d U hc hd).chart.target =
      (d.inverseOnBase U hd) ⁻¹' c.chart.source := rfl

/-- On its actual domain, BOTH coordinates agree with the original chart
composite. The first projection has not been replaced by an unrelated map. -/
theorem transitionOn_coordinates (z : U × F)
    (hz : z ∈ (c.transitionOn d U hc hd).chart.source) :
    (((c.transitionOn d U hc hd).chart z).1.val,
      ((c.transitionOn d U hc hd).chart z).2) =
      d.chart (c.chart.symm (z.1.val, z.2)) := by
  change (z.1.val, (d.chart (c.inverseOnBase U hc z)).2) =
    d.chart (c.inverseOnBase U hc z)
  exact Prod.ext ((d.chart_fst _ hz).trans (c.projection_inverseOnBase U hc z)).symm rfl

/-- The inverse coordinates likewise equal the original reverse chart composite. -/
theorem transitionOn_inverse_coordinates (z : U × F)
    (hz : z ∈ (c.transitionOn d U hc hd).chart.target) :
    (((c.transitionOn d U hc hd).chart.symm z).1.val,
      ((c.transitionOn d U hc hd).chart.symm z).2) =
      c.chart (d.chart.symm (z.1.val, z.2)) := by
  change (z.1.val, (c.chart (d.inverseOnBase U hd z)).2) =
    c.chart (d.inverseOnBase U hd z)
  exact Prod.ext ((c.chart_fst _ hz).trans (d.projection_inverseOnBase U hd z)).symm rfl

/-- The natural transition germ uses the actual intersection of the two base opens. -/
@[expose] def overlapTransition :
    SectionNeighborhoodEquiv (productZeroSectionMap ↥(c.baseSet ⊓ d.baseSet) F)
      (productProjectionMap ↥(c.baseSet ⊓ d.baseSet) F)
      (productZeroSectionMap ↥(c.baseSet ⊓ d.baseSet) F)
      (productProjectionMap ↥(c.baseSet ⊓ d.baseSet) F) :=
  c.transitionOn d (c.baseSet ⊓ d.baseSet) inf_le_left inf_le_right

/-- The reversed transition is the inverse at the germ level on the same base. -/
theorem transitionOn_symm_germ :
    SectionNeighborhoodEquiv.GermEq (c.transitionOn d U hc hd).symm
      (d.transitionOn c U hd hc) := by
  apply SectionNeighborhoodEquiv.germEq_of_eqOn_source_inter
  intro z _
  rfl

/-- A chart's self-transition is the original identity germ. -/
theorem transitionOn_self_germ :
    SectionNeighborhoodEquiv.GermEq (c.transitionOn c U hc hc)
      (SectionNeighborhoodEquiv.refl (productZeroSectionMap U F) (productProjectionMap U F)) := by
  apply SectionNeighborhoodEquiv.germEq_of_eqOn_source_inter
  intro z _
  change (z.1, (c.chart (c.inverseOnBase U hc z)).2) = z
  rw [c.chart_inverseOnBase U hc z]

/-- The transition cocycle law holds as an actual section germ. Cancellation
of the middle chart is used only on the proved actual composite source. -/
theorem transitionOn_cocycle_germ (e : TopologicalMicrobundleChart F i p)
    (he : U ≤ e.baseSet) :
    SectionNeighborhoodEquiv.GermEq
      ((c.transitionOn d U hc hd).trans (d.transitionOn e U hd he))
      (c.transitionOn e U hc he) := by
  apply SectionNeighborhoodEquiv.germEq_of_eqOn_source_inter
  intro z hz
  have hcd : c.inverseOnBase U hc z ∈ d.chart.source := hz.1.1
  change (z.1, (e.chart (d.inverseOnBase U hd
    (z.1, (d.chart (c.inverseOnBase U hc z)).2))).2) =
      (z.1, (e.chart (c.inverseOnBase U hc z)).2)
  rw [d.inverseOnBase_coordinates U hd z.1 _ hcd (c.projection_inverseOnBase U hc z)]

end Smoothability.TopologicalMicrobundleChart
