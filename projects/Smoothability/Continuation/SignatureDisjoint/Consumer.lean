import Continuation.SignatureDisjoint.All

/-! The actual integration map on a countable disjoint family covers the empty case as well. -/
noncomputable section
open Set Function TopologicalSpace IndexTheory.DeRham
open scoped Manifold ContDiff
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
example (U : ℕ → Opens M) (hU : Pairwise (Disjoint on U)) (h : ∀ i, IsDeRhamIso I (U i)) :
    Function.Bijective (deRhamHom (I := I) (M := ↥(⨆ i, U i)) 4) :=
  isDeRhamIso_iSup_of_pairwiseDisjoint I hU h 4

example (U : Empty → Opens M) : IsDeRhamIso I (⨆ i, U i : Opens M) :=
  isDeRhamIso_iSup_of_pairwiseDisjoint I (U := U)
    (fun i => nomatch i) (fun i => nomatch i)
