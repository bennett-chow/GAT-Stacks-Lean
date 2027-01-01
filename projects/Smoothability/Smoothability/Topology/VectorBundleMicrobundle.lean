/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TopologicalMicrobundle
public import Mathlib.Topology.VectorBundle.Basic

/-! # Original vector bundles as microbundles

An original real topological vector bundle supplies a microbundle on its actual
zero section and total-space projection. Each local microbundle chart is exactly
an original linear bundle trivialization, with its original full-product target.
No shrinking, replacement topology, finite-dimensionality or compactness is used.
Reference: Friedl--Nagel--Orson--Powell, *A survey of the foundations of
four-manifold theory in the topological category*, section 6.2, Definition 6.15
and its neighborhood-equivalence discussion (p. 48), and Definition 6.18 (p. 49).
The consulted source is `work/ks-references/GuideTopMfd.pdf`, from
https://www.maths.gla.ac.uk/~mpowell/GuideTopMfd.pdf.

-/

public section
noncomputable section

open Bundle Set TopologicalSpace

namespace Smoothability

variable {B : Type*} [TopologicalSpace B]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type*) [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The actual zero section, bundled using its continuity in the original total-space topology. -/
@[expose] def vectorBundleZeroSectionMap : C(B, TotalSpace F E) :=
  ⟨zeroSection F E, Bundle.Trivialization.continuous_zeroSection ℝ⟩

/-- The actual total-space projection with its original continuity proof. -/
@[expose] def vectorBundleProjectionMap : C(TotalSpace F E, B) :=
  ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩

/-- The original projection composed with the original zero section is the identity. -/
theorem vectorBundleProjectionMap_zeroSection (b : B) :
    vectorBundleProjectionMap F E (vectorBundleZeroSectionMap F E b) = b := rfl

/-- An actual linear bundle trivialization is already a full-model microbundle
chart for the original zero section and projection. -/
@[expose] def vectorBundleMicrobundleChart (e : Trivialization F (π F E)) [e.IsLinear ℝ] :
    TopologicalMicrobundleChart F (vectorBundleZeroSectionMap F E)
      (vectorBundleProjectionMap F E) where
  baseSet := ⟨e.baseSet, e.open_baseSet⟩
  chart := e.toOpenPartialHomeomorph
  target_eq := e.target_eq
  section_mem_source := fun _ hb => e.mem_source.mpr hb
  chart_section := fun _ hb => e.zeroSection ℝ hb
  chart_fst := fun _ hx => e.coe_fst hx

/-- The microbundle base neighborhood is exactly the original bundle chart's base set. -/
theorem vectorBundleMicrobundleChart_baseSet (e : Trivialization F (π F E)) [e.IsLinear ℝ] :
    ((vectorBundleMicrobundleChart F E e).baseSet : Set B) = e.baseSet := rfl

/-- The underlying open partial homeomorphism is the original trivialization. -/
theorem vectorBundleMicrobundleChart_chart (e : Trivialization F (π F E)) [e.IsLinear ℝ] :
    (vectorBundleMicrobundleChart F E e).chart = e.toOpenPartialHomeomorph := rfl

/-- The full inverse image of the base neighborhood is the actual source. -/
theorem vectorBundleMicrobundleChart_source (e : Trivialization F (π F E)) [e.IsLinear ℝ] :
    (vectorBundleMicrobundleChart F E e).chart.source =
      (π F E) ⁻¹' e.baseSet := e.source_eq

/-- The actual target is the whole original base-neighborhood-by-model product. -/
theorem vectorBundleMicrobundleChart_target (e : Trivialization F (π F E)) [e.IsLinear ℝ] :
    (vectorBundleMicrobundleChart F E e).chart.target = e.baseSet ×ˢ (univ : Set F) :=
  e.target_eq

/-- The microbundle coordinates are exactly the original trivialization coordinates. -/
theorem vectorBundleMicrobundleChart_apply (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (v : TotalSpace F E) : (vectorBundleMicrobundleChart F E e).chart v = e v := rfl

/-- On an original fibre, the microbundle chart uses the original continuous linear equivalence. -/
theorem vectorBundleMicrobundleChart_apply_mk (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (b : B) (hb : b ∈ e.baseSet) (v : E b) :
    (vectorBundleMicrobundleChart F E e).chart (TotalSpace.mk b v) =
      (b, e.continuousLinearEquivAt ℝ b hb v) :=
  e.apply_eq_prod_continuousLinearEquivAt ℝ b hb v

/-- The inverse microbundle chart uses the inverse of that same original fibre equivalence. -/
theorem vectorBundleMicrobundleChart_symm_apply (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (b : B) (hb : b ∈ e.baseSet) (v : F) :
    (vectorBundleMicrobundleChart F E e).chart.symm (b, v) =
      TotalSpace.mk b ((e.continuousLinearEquivAt ℝ b hb).symm v) :=
  e.symm_apply_eq_mk_continuousLinearEquivAt_symm b hb v

/-- The genuine source-to-product homeomorphism retains the original vector-bundle coordinates. -/
theorem vectorBundleMicrobundleChart_homeomorph_coordinates
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (v : (vectorBundleMicrobundleChart F E e).totalSet) :
    (((vectorBundleMicrobundleChart F E e).homeomorph v).1.val,
      ((vectorBundleMicrobundleChart F E e).homeomorph v).2) = e v.val :=
  (vectorBundleMicrobundleChart F E e).homeomorph_coordinates v

/-- The original atlas chart at a base point supplies its microbundle chart. -/
@[expose] def vectorBundleMicrobundleChartAt (b : B) :
    TopologicalMicrobundleChart F (vectorBundleZeroSectionMap F E)
      (vectorBundleProjectionMap F E) :=
  vectorBundleMicrobundleChart F E (trivializationAt F E b)

/-- The original base point lies in the microbundle chart chosen from its actual atlas. -/
theorem mem_vectorBundleMicrobundleChartAt_baseSet (b : B) :
    b ∈ (vectorBundleMicrobundleChartAt F E b).baseSet :=
  mem_baseSet_trivializationAt F E b

/-- The chosen microbundle chart is precisely the original atlas trivialization. -/
theorem vectorBundleMicrobundleChartAt_chart (b : B) :
    (vectorBundleMicrobundleChartAt F E b).chart =
      (trivializationAt F E b).toOpenPartialHomeomorph := rfl

/-- Every original real topological vector bundle is a microbundle for its original
zero section and projection. No local bijectivity premise, finite-dimensionality,
compactness, separation or nonempty-base assumption is required. -/
theorem isTopologicalMicrobundle_vectorBundle :
    IsTopologicalMicrobundle F (vectorBundleZeroSectionMap F E)
      (vectorBundleProjectionMap F E) where
  projection_section := vectorBundleProjectionMap_zeroSection F E
  locally_trivial := fun b =>
    ⟨vectorBundleMicrobundleChartAt F E b, mem_vectorBundleMicrobundleChartAt_baseSet F E b⟩

end Smoothability
