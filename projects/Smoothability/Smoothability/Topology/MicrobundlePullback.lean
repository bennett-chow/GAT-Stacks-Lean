/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TopologicalMicrobundle

/-! # Actual pullbacks of microbundles

The total space is the original fibre-product subtype
`{z : A × X // f z.1 = p z.2}`, with its ordinary subspace topology. This is
the same concrete carrier used by `TopCat.pullbackCone`; no replacement
topology or abstract classification is involved.

The pinned `Bundle.Trivialization.pullback` constructs pullbacks of full
dependent fibre bundles. A general microbundle only controls a neighborhood of
its section, so its local chart is pulled back directly here. Its new base is
the actual preimage of the old base set; its target remains the full model.
The original section supplies irrelevant inverse values outside that base,
without a nonempty-space assumption. No norm or separation condition is needed.
-/

public section
noncomputable section

open Set TopologicalSpace Topology

namespace Smoothability

namespace MicrobundlePullback

variable {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]

/-- The actual fibre product with its inherited subtype topology. -/
abbrev Space (f : C(A, B)) (p : C(X, B)) := {z : A × X // f z.1 = p z.2}

/-- Projection from the actual pullback to its new base. -/
@[expose] def projection (f : C(A, B)) (p : C(X, B)) : C(Space f p, A) :=
  ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩

/-- The actual map to the original total space. -/
@[expose] def lift (f : C(A, B)) (p : C(X, B)) : C(Space f p, X) :=
  ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩

/-- The original fibre-product square commutes as an equality of continuous maps. -/
theorem projection_lift (f : C(A, B)) (p : C(X, B)) :
    f.comp (projection f p) = p.comp (lift f p) := by
  ext z
  exact z.property

/-- The pulled-back original section. Its fibre-product membership follows from
the original projection-section equation. -/
@[expose] def sectionMap (f : C(A, B)) (i : C(B, X)) (p : C(X, B))
    (hi : ∀ b, p (i b) = b) : C(A, Space f p) :=
  ⟨fun a => ⟨(a, i (f a)), (hi (f a)).symm⟩,
    (continuous_id.prodMk (i.continuous.comp f.continuous)).subtype_mk _⟩

/-- The original pulled section is exactly `(a,i(f(a)))`. -/
theorem sectionMap_val (f : C(A, B)) (i : C(B, X)) (p : C(X, B))
    (hi : ∀ b, p (i b) = b) (a : A) :
    (sectionMap f i p hi a).val = (a, i (f a)) := rfl

/-- The original pullback projection is a left inverse of the actual pulled section. -/
theorem projection_sectionMap (f : C(A, B)) (i : C(B, X)) (p : C(X, B))
    (hi : ∀ b, p (i b) = b) (a : A) :
    projection f p (sectionMap f i p hi a) = a := rfl

/-- The pulled section maps to the original section at the actual image base point. -/
theorem lift_sectionMap (f : C(A, B)) (i : C(B, X)) (p : C(X, B))
    (hi : ∀ b, p (i b) = b) :
    (lift f p).comp (sectionMap f i p hi) = i.comp f := rfl

end MicrobundlePullback

namespace TopologicalMicrobundleChart

variable {A B X F : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace F] [Zero F]
  {i : C(B, X)} {p : C(X, B)}
  (c : TopologicalMicrobundleChart F i p) (f : C(A, B))

theorem pullback_mem_base_of_source (z : MicrobundlePullback.Space f p)
    (hz : z.val.2 ∈ c.chart.source) : f z.val.1 ∈ c.baseSet := by
  rw [z.property]
  exact c.projection_mem_baseSet ⟨z.val.2, hz⟩

theorem pullback_original_target (a : A) (v : F) (ha : f a ∈ c.baseSet) :
    (f a, v) ∈ c.chart.target := by
  rw [c.target_eq]
  exact ⟨ha, trivial⟩

theorem pullback_inverse_membership (a : A) (v : F) (ha : f a ∈ c.baseSet) :
    f a = p (c.chart.symm (f a, v)) := by
  have ht := c.pullback_original_target f a v ha
  have h := c.chart_fst (c.chart.symm (f a, v)) (c.chart.map_target ht)
  rw [c.chart.right_inv ht] at h
  exact h

/-- Outside the actual target base, the original section gives a harmless total
inverse value. No outside continuity or inverse identity is asserted. -/
@[expose] def pullbackInverse (hi : ∀ b, p (i b) = b) (z : A × F) :
    MicrobundlePullback.Space f p := by
  classical
  exact if hz : f z.1 ∈ c.baseSet then
    ⟨(z.1, c.chart.symm (f z.1, z.2)), c.pullback_inverse_membership f z.1 z.2 hz⟩
  else MicrobundlePullback.sectionMap f i p hi z.1

theorem pullbackInverse_val (hi : ∀ b, p (i b) = b) (z : A × F)
    (hz : f z.1 ∈ c.baseSet) :
    (c.pullbackInverse f hi z).val = (z.1, c.chart.symm (f z.1, z.2)) := by
  classical
  dsimp [pullbackInverse]
  rw [dite_eq_left hz]

/-- The actual pulled-back open partial homeomorphism. The source controls the
old total-space coordinate; the target is the full product over the new base set. -/
@[expose] def pullbackCoordinates (hi : ∀ b, p (i b) = b) :
    OpenPartialHomeomorph (MicrobundlePullback.Space f p) (A × F) where
  toFun z := (z.val.1, (c.chart z.val.2).2)
  invFun := c.pullbackInverse f hi
  source := (MicrobundlePullback.lift f p) ⁻¹' c.chart.source
  target := (f ⁻¹' (c.baseSet : Set B)) ×ˢ (univ : Set F)
  map_source' z hz := ⟨c.pullback_mem_base_of_source f z hz, trivial⟩
  map_target' z hz := by
    change (c.pullbackInverse f hi z).val.2 ∈ c.chart.source
    rw [c.pullbackInverse_val f hi z hz.1]
    exact c.chart.map_target (c.pullback_original_target f z.1 z.2 hz.1)
  left_inv' z hz := by
    apply Subtype.ext
    rw [c.pullbackInverse_val f hi _ (c.pullback_mem_base_of_source f z hz)]
    have hcoord : (f z.val.1, (c.chart z.val.2).2) = c.chart z.val.2 :=
      Prod.ext (z.property.trans (c.chart_fst z.val.2 hz).symm) rfl
    rw [hcoord]
    exact Prod.ext rfl (c.chart.left_inv (x := z.val.2) hz)
  right_inv' z hz := by
    change ((c.pullbackInverse f hi z).val.1,
      (c.chart (c.pullbackInverse f hi z).val.2).2) = z
    rw [c.pullbackInverse_val f hi z hz.1,
      c.chart.right_inv (c.pullback_original_target f z.1 z.2 hz.1)]
  open_source := c.chart.open_source.preimage (MicrobundlePullback.lift f p).continuous
  open_target := (c.baseSet.isOpen.preimage f.continuous).prod isOpen_univ
  continuousOn_toFun :=
    (MicrobundlePullback.projection f p).continuous.continuousOn.prodMk
      (continuous_snd.comp_continuousOn
        (c.chart.continuousOn.comp (MicrobundlePullback.lift f p).continuous.continuousOn
          (fun _ hz => hz)))
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    let T : Set (A × F) := (f ⁻¹' (c.baseSet : Set B)) ×ˢ (univ : Set F)
    have hc : Continuous fun z : T => c.chart.symm (f z.val.1, z.val.2) :=
      c.chart.continuousOn_symm.comp_continuous
        ((f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val))
        (fun z => c.pullback_original_target f z.val.1 z.val.2 z.property.1)
    have heq : (fun z : T => (c.pullbackInverse f hi z.val).val) =
        (fun z : T => (z.val.1, c.chart.symm (f z.val.1, z.val.2))) := by
      funext z
      exact c.pullbackInverse_val f hi z.val z.property.1
    have hval : Continuous fun z : T => (c.pullbackInverse f hi z.val).val := by
      rw [heq]
      exact (continuous_fst.comp continuous_subtype_val).prodMk hc
    exact continuous_induced_rng.mpr hval

/-- Pull back an original microbundle chart on the actual fibre-product space. -/
@[expose] def pullbackChart (hi : ∀ b, p (i b) = b) :
    TopologicalMicrobundleChart F (MicrobundlePullback.sectionMap f i p hi)
      (MicrobundlePullback.projection f p) where
  baseSet := ⟨f ⁻¹' (c.baseSet : Set B), c.baseSet.isOpen.preimage f.continuous⟩
  chart := c.pullbackCoordinates f hi
  target_eq := rfl
  section_mem_source := fun a ha => c.section_mem_source (f a) ha
  chart_section := by
    intro a ha
    change (a, (c.chart (i (f a))).2) = (a, 0)
    rw [c.chart_section (f a) ha]
  chart_fst := fun _ _ => rfl

/-- The local base is exactly the actual preimage of the old local base. -/
theorem pullbackChart_baseSet (hi : ∀ b, p (i b) = b) :
    ((c.pullbackChart f hi).baseSet : Set A) = f ⁻¹' (c.baseSet : Set B) := rfl

/-- The actual source is the inverse image of the old chart source under the lift. -/
theorem pullbackChart_source (hi : ∀ b, p (i b) = b) :
    (c.pullbackChart f hi).chart.source =
      (MicrobundlePullback.lift f p) ⁻¹' c.chart.source := rfl

/-- Every model vector over the preimage base lies in the actual target. -/
theorem pullbackChart_target (hi : ∀ b, p (i b) = b) :
    (c.pullbackChart f hi).chart.target =
      (f ⁻¹' (c.baseSet : Set B)) ×ˢ (univ : Set F) := rfl

/-- Pullback coordinates retain the original chart's actual fibre coordinate. -/
theorem pullbackChart_apply (hi : ∀ b, p (i b) = b)
    (z : MicrobundlePullback.Space f p) :
    (c.pullbackChart f hi).chart z = (z.val.1, (c.chart z.val.2).2) := rfl

/-- On its entire actual target, the inverse uses the original inverse chart. -/
theorem pullbackChart_symm_apply (hi : ∀ b, p (i b) = b)
    (a : A) (v : F) (ha : f a ∈ c.baseSet) :
    ((c.pullbackChart f hi).chart.symm (a, v)).val =
      (a, c.chart.symm (f a, v)) :=
  c.pullbackInverse_val f hi (a, v) ha

end TopologicalMicrobundleChart

namespace IsTopologicalMicrobundle

variable {A B X F : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace F] [Zero F]
  {i : C(B, X)} {p : C(X, B)}

/-- An actual microbundle pulls back along every continuous base map, on the
original fibre product with its actual pulled section and projection. -/
theorem pullback (h : IsTopologicalMicrobundle F i p) (f : C(A, B)) :
    IsTopologicalMicrobundle F (MicrobundlePullback.sectionMap f i p h.projection_section)
      (MicrobundlePullback.projection f p) where
  projection_section := MicrobundlePullback.projection_sectionMap f i p h.projection_section
  locally_trivial := by
    intro a
    obtain ⟨c, hc⟩ := h.locally_trivial (f a)
    exact ⟨c.pullbackChart f h.projection_section, hc⟩

end IsTopologicalMicrobundle

end Smoothability
