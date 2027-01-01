/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.Construction
public import Smoothability.ConnectedSum.Swap
public import Smoothability.Topology.CoordinateCollapse
public import Smoothability.Topology.PuncturedChartExtension
public import Smoothability.Topology.OpenGluingMap
public import Mathlib.Topology.Homotopy.Affine

/-! # Actual collapse maps from the chosen connected sum to its inputs -/

public section
noncomputable section

open Set Topology Metric ContinuousMap EuclideanGeometry

namespace Smoothability.ChartConnectedSum

universe u
variable {E M N : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  (f : C(E, M)) (hf : IsOpenEmbedding f) (g : C(E, N)) (hg : IsOpenEmbedding g)

/-- The collapse to the first summand agrees up to homotopy with its punctured
inclusion, is nullhomotopic on the second summand, and is exactly the identity
outside the first coordinate ball of radius two. -/
theorem exists_pinchLeft :
    ∃ P : C(ChartConnectedSum f hf g hg, M),
      Homotopic (P.comp (left f hf g hg)) (ContinuousMap.subtypeVal _) ∧
      Homotopic (P.comp (right f hf g hg)) (ContinuousMap.const _ (f 0)) ∧
      (∀ x : ↥({f 0}ᶜ : Set M), (x : M) ∉ f '' ball (0 : E) 2 → P (left f hf g hg x) = x) ∧
      (∀ x : ↥({f 0}ᶜ : Set M), (x : M) ∉ range f →
        ∀ z, P z = x → z = left f hf g hg x) := by
  obtain ⟨F, hFhom, hFcoord, hFfix⟩ := exists_coordinateCollapse f hf
  let h : C(↥({0}ᶜ : Set E), E) :=
    ⟨fun v => radialShrink (puncturedInversionHomeomorph v : E),
      continuous_radialShrink.comp
        (continuous_subtype_val.comp puncturedInversionHomeomorph.continuous)⟩
  have hh (v : ↥({0}ᶜ : Set E)) (hv : 1 ≤ ‖(v : E)‖) : h v = 0 := by
    apply radialShrink_eq_zero
    rw [norm_puncturedInversionHomeomorph]
    exact (div_le_one (lt_of_lt_of_le zero_lt_one hv)).mpr hv
  obtain ⟨R, hR, hRo⟩ := exists_puncturedChart_extension g hg h 0 hh
  let A : C(↥({f 0}ᶜ : Set M), M) := F.comp (ContinuousMap.subtypeVal _)
  let B : C(↥({g 0}ᶜ : Set N), M) := f.comp R
  have hcompat (v : puncturedChartRange f hf) :
      A v = B (inversionGluingHomeomorph f hf g hg v) := by
    obtain ⟨w, rfl⟩ := (puncturedChartHomeomorph f hf).surjective v
    rw [inversionGluingHomeomorph_apply_chart]
    change F (f w) = f (R (puncturedChartMap g hg.injective (puncturedInversionHomeomorph w)))
    rw [hR, hFcoord]
    change f (radialShrink (w : E)) =
      f (radialShrink (inversion (0 : E) 1 (inversion (0 : E) 1 (w : E))))
    rw [inversion_inversion _ one_ne_zero]
  let P : C(ChartConnectedSum f hf g hg, M) :=
    OpenGluing.desc (inversionGluingHomeomorph f hf g hg) A B hcompat
  have hPl (x : ↥({f 0}ᶜ : Set M)) : P (left f hf g hg x) = F x :=
    OpenGluing.desc_left _ A B hcompat x
  have hPr (x : ↥({g 0}ᶜ : Set N)) : P (right f hf g hg x) = f (R x) :=
    OpenGluing.desc_right _ A B hcompat x
  have hPlmap : P.comp (left f hf g hg) = A := by ext x; exact hPl x
  have hPrmap : P.comp (right f hf g hg) = B := by ext x; exact hPr x
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · rw [hPlmap]
    exact hFhom.symm.comp (Homotopic.refl (ContinuousMap.subtypeVal _))
  · rw [hPrmap]
    exact (Homotopic.refl f).comp ⟨Homotopy.affine R (ContinuousMap.const _ 0)⟩
  · intro x hx
    rw [hPl, hFfix x hx]
  · intro x hx z hz
    have hzcover : z ∈ range (left f hf g hg) ∪ range (right f hf g hg) := by
      rw [range_left_union_range_right]
      trivial
    rcases hzcover with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [hPl] at hz
      by_cases hy : (y : M) ∈ range f
      · obtain ⟨v, hv⟩ := hy
        have hFy : F y ∈ range f := by rw [← hv, hFcoord]; exact mem_range_self _
        exact (hx (hz ▸ hFy)).elim
      · have hyb : (y : M) ∉ f '' ball (0 : E) 2 := fun h => hy (image_subset_range _ _ h)
        rw [hFfix y hyb] at hz
        exact congrArg (left f hf g hg) (Subtype.ext hz)
    · rw [hPr] at hz
      exact (hx ⟨R y, hz⟩).elim

/-- The collapse to the second summand has the symmetric geometric properties. -/
theorem exists_pinchRight :
    ∃ P : C(ChartConnectedSum f hf g hg, N),
      Homotopic (P.comp (left f hf g hg)) (ContinuousMap.const _ (g 0)) ∧
      Homotopic (P.comp (right f hf g hg)) (ContinuousMap.subtypeVal _) ∧
      (∀ x : ↥({g 0}ᶜ : Set N), (x : N) ∉ g '' ball (0 : E) 2 → P (right f hf g hg x) = x) ∧
      (∀ x : ↥({g 0}ᶜ : Set N), (x : N) ∉ range g →
        ∀ z, P z = x → z = right f hf g hg x) := by
  obtain ⟨P, hl, hr, hfix, hfiber⟩ := exists_pinchLeft g hg f hf
  let Q : C(ChartConnectedSum f hf g hg, N) := P.comp (swapMap f hf g hg)
  have hQl : Q.comp (left f hf g hg) = P.comp (right g hg f hf) := by
    ext x
    exact congrArg P (swapMap_left f hf g hg x)
  have hQr : Q.comp (right f hf g hg) = P.comp (left g hg f hf) := by
    ext x
    exact congrArg P (swapMap_right f hf g hg x)
  refine ⟨Q, hQl ▸ hr, hQr ▸ hl, ?_, ?_⟩
  · intro x hx
    change P (swapMap f hf g hg (right f hf g hg x)) = x
    rw [swapMap_right]
    exact hfix x hx
  · intro x hx z hz
    apply (swapHomeomorph f hf g hg).injective
    change swapMap f hf g hg z = swapMap f hf g hg (right f hf g hg x)
    rw [swapMap_right]
    exact hfiber x hx (swapMap f hf g hg z) hz

end Smoothability.ChartConnectedSum
