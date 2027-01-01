import Continuation.SignatureSmoothDualComparison.All

/-! Ordinary real degree-two classes are detected by their evaluations on smooth homology. -/
noncomputable section
open IndexTheory.DeRham
open scoped Manifold ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

example (x : ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) 2)
    (h : ∀ z : smoothSingularHomology I M 2,
      ssetKroneckerPairing _ 2 x (smoothToSingularHomologyMap 2 z) = 0) : x = 0 := by
  apply (singularToSmoothCohomology_bijective_of_boundaryless I M 2).1
  rw [map_zero, eq_zero_iff_kroneckerPairing_eq_zero]
  intro z
  rw [kroneckerPairing_singularToSmoothCohomology]
  exact h z
