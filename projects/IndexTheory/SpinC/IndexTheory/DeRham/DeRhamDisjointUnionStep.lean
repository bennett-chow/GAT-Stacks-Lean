import IndexTheory.DeRham.DeRhamTheoremSkeleton
import IndexTheory.DeRham.SmoothSingularDisjointUnion

/-! # The disjoint-union step of the de Rham theorem

For pairwise disjoint open sets `U i` of a boundaryless manifold `N`, the de Rham homomorphism of
`⨆ i, U i` is conjugate, through the restriction isomorphisms `djCohomologyEquiv` (de Rham) and
`sdjCohomologyEquiv` (smooth singular), to the product of the de Rham homomorphisms of the
`U i` (`sdjCohomologyEquiv_deRhamHom`). Hence it is bijective when each of them is: this proves
(H3) `DisjointUnionStep I N` (`disjointUnionStep`), and the compact de Rham theorem now needs only
the two Mayer–Vietoris steps (`deRhamTheorem_of_compactSpace'`).
-/

noncomputable section

open Set Function TopologicalSpace
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u v w

section Step

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {N : Type w} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [BoundarylessManifold I N]

/-- If each of the pairwise disjoint open sets `U i` is de Rham, so is `⨆ i, U i`
(any index type). -/
theorem isDeRhamIso_iSup_of_pairwiseDisjoint {ι : Type*} {U : ι → Opens N}
    (hU : Pairwise (Disjoint on U)) (hUi : ∀ i, IsDeRhamIso I (U i)) :
    IsDeRhamIso I (⨆ i, U i : Opens N) := by
  intro k
  have hcomm : (sdjCohomologyEquiv I hU k) ∘ (deRhamHom (I := I) (M := (⨆ i, U i : Opens N)) k) =
      (fun (x : ∀ i, deRhamCohomology (IM := I) (M := U i) k) i => deRhamHom k (x i)) ∘
        (djCohomologyEquiv I hU k) :=
    funext (sdjCohomologyEquiv_deRhamHom I hU k)
  have hpi : Function.Bijective
      (fun (x : ∀ i, deRhamCohomology (IM := I) (M := U i) k) i => deRhamHom k (x i)) := by
    constructor
    · intro x y hxy
      funext i
      exact (hUi i k).1 (congrFun hxy i)
    · intro y
      choose x hx using fun i => (hUi i k).2 (y i)
      exact ⟨x, funext hx⟩
  refine ((sdjCohomologyEquiv I hU k).bijective.of_comp_iff' _).mp ?_
  rw [hcomm]
  exact hpi.comp (djCohomologyEquiv I hU k).bijective

/-- **(H3) proved**: countable disjoint unions of de Rham open sets are de Rham. -/
theorem disjointUnionStep : DisjointUnionStep I N := fun _ hU hUi =>
  isDeRhamIso_iSup_of_pairwiseDisjoint I hU hUi

end Step

section Compact

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **De Rham theorem for a compact manifold, conditional only on the two Mayer–Vietoris
steps** (for open subsets of the model space `E` and of `M`). -/
theorem deRhamTheorem_of_compactSpace' [FiniteDimensional ℝ E] [CompactSpace M]
    (hMVE : MayerVietorisStep 𝓘(ℝ, E) E) (hMVM : MayerVietorisStep I M) : IsDeRhamIso I M :=
  deRhamTheorem_of_compactSpace I hMVE (disjointUnionStep 𝓘(ℝ, E)) hMVM

end Compact

end IndexTheory.DeRham
