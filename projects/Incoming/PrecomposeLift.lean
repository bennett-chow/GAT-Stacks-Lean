/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the range of the resolution lift.
-/
import ProjectiveLabelTransport


noncomputable section

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S V : Type} [TopologicalSpace S] [TopologicalSpace V]
    [ChartedSpace E S] [ChartedSpace E V]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

variable {U : Type} [TopologicalSpace U] [ChartedSpace E U]

/-- An identification of the entire resolution open with the labels
preserves the image of the section and its principal-open description. -/
theorem precompose_lift (c : U ≃ₘ⟮IC, IC⟯ S) (k : S → V)
    (hk : nativeDiscPointForward E k) (hp : nativeDiscPrincipalRange E (range k)) :
    nativeDiscPointForward E (k ∘ c) ∧ Function.Injective (k ∘ c) ∧
      nativeDiscPrincipalRange E (range (k ∘ c)) := by
  obtain ⟨h, D, e, he, he'⟩ := hk
  have hr : range (k ∘ c) = range k := by
    rw [range_comp, show range (c : U → S) = univ from c.surjective.range_eq, image_univ]
  refine ⟨⟨h.comp c.contMDiff, D, c.trans e, he.trans hr.symm, fun x => he' (c x)⟩,
    ?_, by rwa [hr]⟩
  intro x y hxy
  apply c.injective
  apply e.injective
  exact Subtype.ext ((he' (c x)).trans (hxy.trans (he' (c y)).symm))

end MMPCheck
end
