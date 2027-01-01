/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Topology.Morse.SublevelEuclidean
import DifferentialGeometry.Topology.Morse.RegularSublevelBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Smooth zero extension from regular sublevels

We use the canonical Euclidean half-space structure on a regular sublevel of a
boundaryless manifold. Interior-supported compactly supported smooth functions
extend by zero to smooth functions on the ambient manifold.
-/

noncomputable section
open Manifold Set Function TopologicalSpace
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Morse
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
variable (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
  (hreg : ∀ x : M, f x = a → ¬ IsCriticalPointAt I f x)
local notation "J" => modelWithCornersEuclideanHalfSpace (m + 1)

private theorem exists_sublevel_zeroExtension :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    ∀ (u : SublevelSpace f a → ℝ), ContMDiff J 𝓘(ℝ, ℝ) ∞ u → HasCompactSupport u →
      tsupport u ⊆ (J).interior (SublevelSpace f a) →
      ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧ HasCompactSupport F ∧
        tsupport F ⊆ {x | f x < a} ∧ ∀ x : SublevelSpace f a, F x.1 = u x := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  intro u hu huc hus
  let U : Opens M := ⟨{x | f x < a}, isOpen_lt hf.continuous continuous_const⟩
  let inc : U → SublevelSpace f a := fun x => ⟨x.1, show f x.1 ≤ a from le_of_lt x.2⟩
  have hi : ContMDiff I J ∞ inc := by
    let := manifoldSublevelChartedSpace I f a hf hreg
    have hs := contMDiff_sublevelCorestrict I f a hf hreg
      (Subtype.val : U → M) contMDiff_subtype_val (fun x => le_of_lt x.2)
    exact (manifoldSublevelEuclideanDiffeomorph I f a hf hreg).contMDiff.comp hs
  have hstrict (x : SublevelSpace f a) (hx : x ∈ tsupport u) : f x.1 < a := by
    have hn := ((J).isInteriorPoint_iff_not_isBoundaryPoint x).mp (hus hx)
    exact lt_of_le_of_ne x.2 (fun heq => hn
      ((manifoldSublevelEuclidean_isBoundaryPoint_iff I f a hf hreg x).mpr heq))
  let C : Set M := Subtype.val '' tsupport u
  have hC : IsCompact C := huc.image continuous_subtype_val
  have hCU : C ⊆ (U : Set M) := by
    rintro x ⟨y, hy, rfl⟩
    exact hstrict y hy
  have hK : IsCompact (Subtype.val ⁻¹' C : Set U) :=
    _root_.Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hC
      (by intro x hx; exact ⟨⟨x, hCU hx⟩, rfl⟩)
  let v : U → ℝ := u ∘ inc
  have hvc : HasCompactSupport v := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ (hC.isClosed.preimage continuous_subtype_val)
    intro x hx
    exact ⟨inc x, subset_closure hx, rfl⟩
  let F : M → ℝ := Subtype.val.extend v 0
  have hFs : tsupport F ⊆ (U : Set M) :=
    (hvc.tsupport_extend_zero_subset continuous_subtype_val).trans
      (Subtype.coe_image_subset _ _)
  refine ⟨F, ContMDiff.extend_zero hvc (hu.comp hi),
    hvc.extend_zero continuous_subtype_val, hFs, ?_⟩
  intro x
  by_cases hx : f x.1 < a
  · exact Subtype.val_injective.extend_apply v 0 (⟨x.1, hx⟩ : U)
  · have hux : u x = 0 := by
      by_contra h
      exact hx (hstrict x (subset_closure h))
    have hFx : F x.1 = 0 := by
      by_contra h
      exact hx (hFs (subset_closure h))
    exact hFx.trans hux.symm
/-- Zero extension of a compactly supported smooth scalar function supported in the
manifold interior of a regular sublevel is smooth, compactly supported, and
supported in the strict ambient sublevel. The extension is the actual
`Function.extend` along the inclusion. -/
theorem sublevel_zeroExtension_properties :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
    ∀ (u : SublevelSpace f a → ℝ), ContMDiff J 𝓘(ℝ, ℝ) ∞ u → HasCompactSupport u →
      tsupport u ⊆ (J).interior (SublevelSpace f a) →
      let F := Function.extend (Subtype.val : SublevelSpace f a → M) u 0
      ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ {x | f x < a} := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  intro u hu huc hus
  obtain ⟨F, hF, hFc, hFs, hFu⟩ :=
    exists_sublevel_zeroExtension I f a hf hreg u hu huc hus
  have heq : Function.extend (Subtype.val : SublevelSpace f a → M) u 0 = F := by
    funext x
    by_cases hx : x ∈ sublevel f a
    · exact (Subtype.val_injective.extend_apply u 0 (⟨x, hx⟩ : SublevelSpace f a)).trans
        (hFu ⟨x, hx⟩).symm
    · have hn : ¬ ∃ y : SublevelSpace f a, y.1 = x := by
        rintro ⟨y, rfl⟩
        exact hx y.2
      rw [Function.extend_apply' (f := Subtype.val) u (0 : M → ℝ) x hn]
      apply Eq.symm
      by_contra h
      exact hx (show f x ≤ a from (hFs (subset_closure h)).le)
  simpa only [heq] using And.intro hF (And.intro hFc hFs)

end DifferentialGeometry.Topology.Morse
