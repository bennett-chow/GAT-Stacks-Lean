import IndexTheory.DeRham.SmoothHomologyDisjointUnion
import IndexTheory.DeRham.SmoothContinuousChainMap
import IndexTheory.Topology.SingularHomologyDisjointUnion

/-! # Homology comparison on disjoint unions

The natural smooth-to-continuous comparison is bijective on a disjoint union of opens whenever
it is bijective on each member. The proof uses the actual homology coproducts on both sides.
-/

noncomputable section

open Manifold CategoryTheory CategoryTheory.Limits TopologicalSpace Function AlgebraicTopology
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type u} (U : ι → Opens M)

/-- Bijectivity of the natural homology comparison is closed under disjoint open unions. -/
theorem smoothToSingularHomologyMap_bijective_iSup_of_pairwiseDisjoint
    (hU : Pairwise (Disjoint on U)) (k : ℕ)
    (h : ∀ i, Function.Bijective (smoothToSingularHomologyMap (I := I) (M := U i) k)) :
    Function.Bijective (smoothToSingularHomologyMap (I := I)
      (M := (⨆ i, U i : Opens M)) k) := by
  let R := ModuleCat.of ℝ (ULift.{u} ℝ)
  let S := smoothHomologyDisjointUnionIsColimit I hU k
  let T := DifferentialGeometry.Homology.singularHomologyDisjointUnionIsColimit U R hU k
  let e : Discrete.functor (fun i => smoothSingularHomology I (U i) k) ≅
      Discrete.functor (fun i => ((singularHomologyFunctor (ModuleCat.{u} ℝ) k).obj R).obj
        (TopCat.of (U i))) :=
    Discrete.natIso fun i =>
      (LinearEquiv.ofBijective (smoothToSingularHomologyMap (I := I) (M := U i.as) k)
        (h i.as)).toModuleIso
  let eU := S.coconePointsIsoOfNatIso T e
  have hmap : eU.hom = ModuleCat.ofHom
      (smoothToSingularHomologyMap (I := I) (M := (⨆ i, U i : Opens M)) k) := by
    apply S.hom_ext
    intro i
    change _ ≫ (S.coconePointsIsoOfNatIso T e).hom = _
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (smoothToSingularHomologyMap_natural (Opens.inclusion (le_iSup U i.as))
      (contMDiff_inclusion _) k x).symm
  have hi : IsIso (ModuleCat.ofHom
      (smoothToSingularHomologyMap (I := I) (M := (⨆ i, U i : Opens M)) k)) := by
    rw [← hmap]
    exact Iso.isIso_hom eU
  exact (ConcreteCategory.isIso_iff_bijective _).mp hi

end IndexTheory.DeRham
