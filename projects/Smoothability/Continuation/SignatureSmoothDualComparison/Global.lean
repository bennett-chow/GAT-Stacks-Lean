import Continuation.SignatureSmoothDualComparison.RestrictionEquiv
import Continuation.SignatureSmoothGlobal.Manifold

/-! Restriction of ordinary singular cohomology to smooth simplices is an isomorphism. -/
noncomputable section
open Manifold
open scoped Manifold ContDiff
namespace IndexTheory.DeRham
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- The original cohomology restriction is bijective in all degrees on a boundaryless manifold. -/
theorem singularToSmoothCohomology_bijective_of_boundaryless (k : ℕ) :
    Function.Bijective (singularToSmoothCohomology I M k) :=
  singularToSmoothCohomology_bijective k (smoothToSingularHomologyMap_bijective I M k)

/-- All smooth cohomology classes lift uniquely to ordinary real singular cohomology. -/
theorem existsUnique_singular_class_restricting (k : ℕ) (a : smoothSingularCohomology I M k) :
    ∃! b, singularToSmoothCohomology I M k b = a := by
  have hb := singularToSmoothCohomology_bijective_of_boundaryless I M k
  obtain ⟨b, he⟩ := hb.2 a
  exact ⟨b, he, fun c hc => hb.1 (hc.trans he.symm)⟩

end IndexTheory.DeRham
