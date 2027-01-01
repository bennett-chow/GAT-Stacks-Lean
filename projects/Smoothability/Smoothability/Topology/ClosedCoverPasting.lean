/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousOn

/-!
# Pasting continuous maps on two closed subtypes

The maps need only be defined on their respective closed domains. In particular,
the domains may be inverse images of closed hemispheres under a bundle projection.
-/

public section

open Set

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s t : Set X}

/-- Paste maps on two closed sets covering the source, with agreement on their
intersection. No separation or compactness assumptions on either space are needed. -/
noncomputable def glueClosedCover (hs : IsClosed s) (ht : IsClosed t)
    (hcover : s ∪ t = univ) (f : C(s, Y)) (g : C(t, Y))
    (hfg : ∀ (x : X) (hx : x ∈ s ∩ t), f ⟨x, hx.1⟩ = g ⟨x, hx.2⟩) :
    C(X, Y) := by
  classical
  let F : X → Y := fun x =>
    if hx : x ∈ s then f ⟨x, hx⟩
    else g ⟨x, (compl_subset_iff_union.mpr hcover) hx⟩
  have hleft (x : s) : F x = f x := by
    simp only [F, dite_eq_left x.property, Subtype.coe_eta]
  have hright (x : t) : F x = g x := by
    dsimp only [F]
    split_ifs with hx
    · exact hfg x ⟨hx, x.property⟩
    · rfl
  have hFs : s.domRestrict F = (f : s → Y) := funext hleft
  have hFt : t.domRestrict F = (g : t → Y) := funext hright
  have hcs : ContinuousOn F s := by
    rw [continuousOn_iff_continuous_domRestrict, hFs]
    exact f.continuous
  have hct : ContinuousOn F t := by
    rw [continuousOn_iff_continuous_domRestrict, hFt]
    exact g.continuous
  refine ⟨F, ?_⟩
  rw [← continuousOn_univ, ← hcover]
  exact hcs.union_of_isClosed hct hs ht

@[simp]
theorem glueClosedCover_restrict_left (hs : IsClosed s) (ht : IsClosed t)
    (hcover : s ∪ t = univ) (f : C(s, Y)) (g : C(t, Y))
    (hfg : ∀ (x : X) (hx : x ∈ s ∩ t), f ⟨x, hx.1⟩ = g ⟨x, hx.2⟩) :
    (glueClosedCover hs ht hcover f g hfg).restrict s = f := by
  classical
  ext x
  simp only [restrict_apply, glueClosedCover, coe_mk, dite_eq_left x.property,
    Subtype.coe_eta]

@[simp]
theorem glueClosedCover_restrict_right (hs : IsClosed s) (ht : IsClosed t)
    (hcover : s ∪ t = univ) (f : C(s, Y)) (g : C(t, Y))
    (hfg : ∀ (x : X) (hx : x ∈ s ∩ t), f ⟨x, hx.1⟩ = g ⟨x, hx.2⟩) :
    (glueClosedCover hs ht hcover f g hfg).restrict t = g := by
  classical
  ext x
  simp only [restrict_apply, glueClosedCover, coe_mk]
  split_ifs with hx
  · exact hfg x ⟨hx, x.property⟩
  · rfl

end ContinuousMap
