/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SpacetimeCharts

/-! # Spacetime charts subordinate to the original open spatial domains -/
set_option autoImplicit false
noncomputable section
open Set Manifold TopologicalSpace
open scoped ContDiff
namespace RicciFlow.Geometry.Manifold
open DifferentialGeometry.Analysis.Schauder
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I ∞ M]

/-- The same genuine spacetime chart has a smooth inverse in the original model. -/
theorem openDomainSpacetimeChart_symm_contMDiffOn (U : Opens M) (p : U) :
    ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓘(ℝ, ℝ).prod I) ∞ (openDomainSpacetimeChart I U p).symm
      (openDomainSpacetimeChart I U p).target := by
  have hh : ContMDiffOn
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (𝓘(ℝ, ℝ).prod I) ∞
      (fun z => (z.1, (openDomainEuclideanChart I U p).symm z.2))
      (openDomainSpacetimeChart I U p).target :=
    contMDiffOn_fst.prodMk ((openDomainEuclideanChart_symm_contMDiffOn U p).comp
      contMDiffOn_snd (fun z hz => hz.2))
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hh

end RicciFlow.Geometry.Manifold
