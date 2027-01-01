import Continuation.SignatureDeRhamComplex.All

/-! Integration of a pulled-back native degree-two class on an open submanifold. -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm IndexTheory.DeRham
open scoped Manifold ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]

example (U : TopologicalSpace.Opens M) (x : deRhamCohomology (IM := I) (M := M) 2) :
    deRhamHom 2 (pullbackCohomologyMap (Subtype.val : U → M) contMDiff_subtype_val 2 x) =
      homCohomologyMap (Subtype.val : U → M) contMDiff_subtype_val 2 (deRhamHom 2 x) :=
  deRhamHom_naturality Subtype.val contMDiff_subtype_val 2 x
