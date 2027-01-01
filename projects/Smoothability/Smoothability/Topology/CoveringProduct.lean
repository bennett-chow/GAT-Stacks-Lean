/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # Products of a covering map with an identity map -/

public section
open Set
namespace Smoothability
variable {A E X I : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace I] {f : E → X} {x : X}

/-- An evenly covered neighborhood remains evenly covered after taking a product. -/
theorem isEvenlyCovered_prodMap_id (h : IsEvenlyCovered f x I) (a : A) :
    IsEvenlyCovered (Prod.map (id : A → A) f) (a, x) I := by
  rcases h with ⟨hdisc, U, hx, hU, hfU, H, hH⟩
  refine ⟨hdisc, univ ×ˢ U, ⟨mem_univ a, hx⟩, isOpen_univ.prod hU,
    isOpen_univ.prod hfU, ?_, ?_⟩
  · exact (Homeomorph.Set.prod (univ : Set A) (f ⁻¹' U)).trans
      ((Homeomorph.prodCongr (Homeomorph.refl _) H).trans
        ((Homeomorph.prodAssoc _ _ _).symm.trans
          (Homeomorph.prodCongr (Homeomorph.Set.prod (univ : Set A) U).symm
            (Homeomorph.refl I))))
  · intro p
    apply Prod.ext
    · rfl
    · exact hH ⟨p.1.2, p.2.2⟩

/-- A product with an identity map preserves the covering-map property. -/
theorem isCoveringMap_prodMap_id (hf : IsCoveringMap f) :
    IsCoveringMap (Prod.map (id : A → A) f) :=
  fun p => (isEvenlyCovered_prodMap_id (hf p.2) p.1).to_isEvenlyCovered_preimage

end Smoothability
