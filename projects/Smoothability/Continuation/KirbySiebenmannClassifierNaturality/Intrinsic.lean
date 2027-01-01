import Continuation.KirbySiebenmannClassifierNaturality.Cohomology
import Continuation.KirbySiebenmannClassifierNaturality.Diagonal
import Continuation.KirbySiebenmannIntrinsicClassifier.Tangent

/-! Naturality of the intrinsic topological tangent pullback for actual homeomorphisms. -/
noncomputable section
open CategoryTheory Set TopologicalSpace
namespace Smoothability
open IndexTheory.Donaldson TopologicalHomeomorphismFamily
variable {M P : Type} [TopologicalSpace M] [TopologicalSpace P]
  [T2Space M] [T2Space P] [CompactSpace M] [CompactSpace P]
  [ChartedSpace Model4 M] [ChartedSpace Model4 P]

/-- The intrinsic ordinary-cohomology tangent operation on homeomorphic topological
four-manifolds commutes with the singular pullback of the original homeomorphism. -/
theorem tangentClassifierPullback_homeomorph (e : M ≃ₜ P) (d : ℕ) :
    tangentClassifierPullback M d =
      tangentClassifierPullback P d ≫ TopCat.singularCohomologyMap (classifierBaseHom e) d := by
  obtain ⟨T, _, ht⟩ := exists_diagonal_full_fiber_bundle_neighborhood (M := P)
  choose c hmem hfill using ht
  have hc (i : P) : (c i).FillsOverBase T := hfill i
  let b (i : P) := (c i).pullbackDiagonalHomeomorph e
  let S := homeomorphPullbackDiagonalNeighborhood e T
  have hb (i : P) : (b i).FillsOverBase S := (c i).pullbackDiagonalHomeomorph_fills T (hc i) e
  let U (i : P) := (c i).baseSet
  have hU (x : P) : ∃ i, x ∈ U i := ⟨x, hmem x⟩
  have hW (x : M) : ∃ i, x ∈ (b i).baseSet := hU (e x)
  let f := chartCechBarMap (B := TopCat.of P) (E := Model4)
    (s := topologicalDiagonalSection (M := P)) (π := topologicalDiagonalProjection (M := P)) T c hc
  have h := chartCechBarMap_pullbackDiagonal e T c hc
  refine (tangentClassifierPullback_eq M d S b hb hW).trans ?_
  refine Eq.trans ?_ (congrArg (fun k => k ≫ TopCat.singularCohomologyMap (classifierBaseHom e) d)
    (tangentClassifierPullback_eq P d T c hc hU).symm)
  exact (congrArg (fun k => chartClassifierPullback (M := TopCat.of M) (E := Model4)
    (fun i => (b i).baseSet) hW k d) h).trans
    (chartClassifierPullback_preimage (classifierBaseHom e) U hU f d)

end Smoothability
