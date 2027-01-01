/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.OpenDomainCharts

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

/-- Time is unchanged; the spatial chart is the genuine chart on the original
open domain, viewed on the ambient manifold. -/
def openDomainSpacetimeChart (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (U : Opens M) (p : U) :
    OpenPartialHomeomorph (ℝ × M) (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  (OpenPartialHomeomorph.refl ℝ).prod (openDomainEuclideanChart I U p)

@[simp] theorem openDomainSpacetimeChart_symm_apply (U : Opens M) (p : U)
    (z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    (openDomainSpacetimeChart I U p).symm z =
      (z.1, ((extChartAt I p).symm ((toEuclidean (E := E)).symm z.2)).val) := rfl

@[simp] theorem openDomainSpacetimeChart_apply_coe (U : Opens M) (p x : U) (t : ℝ) :
    openDomainSpacetimeChart I U p (t, x.val) =
      (t, toEuclidean (extChartAt I p x)) := by
  exact Prod.ext rfl (openDomainEuclideanChart_apply_coe U p x)

/-- The spacetime chart inverse is exactly the scalar representation already
used by the pointed analytic equations. -/
theorem openDomainSpacetimeChart_scalar_representation (U : Opens M) (p : U)
    (f : ℝ → M → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Function.uncurry f ((openDomainSpacetimeChart I U p).symm (t, y)) =
      parabolicEuclideanChartRepresentation I p (fun s x => f s x.val) t y := rfl

variable [IsManifold I ∞ M]

/-- The time-preserving product chart is smooth in the original product model. -/
theorem openDomainSpacetimeChart_contMDiffOn (U : Opens M) (p : U) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      (openDomainSpacetimeChart I U p) (openDomainSpacetimeChart I U p).source := by
  have hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) ∞
      (fun z : ℝ × M => (z.1, openDomainEuclideanChart I U p z.2))
      ((openDomainSpacetimeChart I U p).source) :=
    contMDiffOn_fst.prodMk ((openDomainEuclideanChart_contMDiffOn U p).comp
      contMDiffOn_snd (fun z hz => hz.2))
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hh

end RicciFlow.Geometry.Manifold
