/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.Construction
public import Smoothability.Topology.OpenGluingMap

/-! # Exchanging the two specified pieces of the chosen connected sum -/

public section
noncomputable section

open Set Topology

namespace Smoothability.ChartConnectedSum

universe u
variable {E M N : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [TopologicalSpace N]
  (f : C(E, M)) (hf : IsOpenEmbedding f) (g : C(E, N)) (hg : IsOpenEmbedding g)

/-- The continuous map exchanging the two original pieces. -/
def swapMap : C(ChartConnectedSum f hf g hg, ChartConnectedSum g hg f hf) :=
  OpenGluing.desc (inversionGluingHomeomorph f hf g hg)
    (right g hg f hf) (left g hg f hf) (by
      intro v
      obtain ⟨w, rfl⟩ := (puncturedChartHomeomorph f hf).surjective v
      rw [inversionGluingHomeomorph_apply_chart]
      change right g hg f hf (puncturedChartMap f hf.injective w) =
        left g hg f hf (puncturedChartMap g hg.injective (puncturedInversionHomeomorph w))
      simpa only [puncturedInversionHomeomorph_apply_apply] using
        (left_chart_eq_right_inversion g hg f hf (puncturedInversionHomeomorph w)).symm)

@[simp]
theorem swapMap_left (x : ↥({f 0}ᶜ : Set M)) :
    swapMap f hf g hg (left f hf g hg x) = right g hg f hf x := by
  exact OpenGluing.desc_left _ _ _ _ x

@[simp]
theorem swapMap_right (x : ↥({g 0}ᶜ : Set N)) :
    swapMap f hf g hg (right f hf g hg x) = left g hg f hf x := by
  exact OpenGluing.desc_right _ _ _ _ x

/-- Exchanging pieces sends the first open piece into the second. -/
theorem mapsTo_swapMap_left :
    MapsTo (swapMap f hf g hg) (range (left f hf g hg)) (range (right g hg f hf)) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨x, (swapMap_left f hf g hg x).symm⟩

/-- Exchanging pieces sends the second open piece into the first. -/
theorem mapsTo_swapMap_right :
    MapsTo (swapMap f hf g hg) (range (right f hf g hg)) (range (left g hg f hf)) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨x, (swapMap_right f hf g hg x).symm⟩

theorem swapMap_swapMap (x : ChartConnectedSum f hf g hg) :
    swapMap g hg f hf (swapMap f hf g hg x) = x := by
  have hx : x ∈ range (left f hf g hg) ∪ range (right f hf g hg) := by
    rw [range_left_union_range_right]
    trivial
  rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> simp only [swapMap_left, swapMap_right]

/-- Exchanging the two chosen coordinate inputs yields a homeomorphism. -/
@[expose] def swapHomeomorph : ChartConnectedSum f hf g hg ≃ₜ ChartConnectedSum g hg f hf where
  toFun := swapMap f hf g hg
  invFun := swapMap g hg f hf
  left_inv := swapMap_swapMap f hf g hg
  right_inv := swapMap_swapMap g hg f hf
  continuous_toFun := (swapMap f hf g hg).continuous
  continuous_invFun := (swapMap g hg f hf).continuous

end Smoothability.ChartConnectedSum
