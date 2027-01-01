import IndexTheory.Algebra.HomologyExactColimits
import IndexTheory.Algebra.ModuleExactCoproducts
import DifferentialGeometry.Topology.Category.TopCat.SingularCoproduct
import DifferentialGeometry.Topology.SimplicialSet.ChainColimits
import DifferentialGeometry.Topology.OpenCover.Disjoint
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Sets.Opens

/-! # Singular homology on disjoint unions of open sets

The actual inclusion maps from a pairwise disjoint family of open sets exhibit the homology
of their union as their coproduct. The family need not be finite.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology TopologicalSpace Function
open scoped Simplicial

namespace DifferentialGeometry.Homology

universe u v

variable {X : Type u} [TopologicalSpace X] {ι : Type u} (U : ι → Opens X)
  {k : Type v} [Ring k] (R : ModuleCat.{u} k)

/-- The cofan of the actual inclusion maps on continuous singular homology. -/
def singularHomologyDisjointUnionCofan (n : ℕ) :
    Cofan (fun i => ((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj
      (TopCat.of (U i))) :=
  Cofan.mk (((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj
    (TopCat.of (⨆ i, U i : Opens X)))
    (fun i => ((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).map
      (TopCat.ofHom ⟨Opens.inclusion (le_iSup U i), continuous_inclusion _⟩))

/-- Homology of a union of pairwise disjoint opens is their coproduct, for arbitrary families. -/
def singularHomologyDisjointUnionIsColimit (hU : Pairwise (Disjoint on U)) (n : ℕ) :
    IsColimit (singularHomologyDisjointUnionCofan U R n) := by
  let := ModuleCat.hasExactColimitsOfShape_discrete k ι
  let := HomologicalComplex.homologyFunctor_preservesColimitsOfShape_of_exactColimits
    (J := Discrete ι) (C := ModuleCat.{u} k) (ComplexShape.down ℕ) n
  let : PreservesColimitsOfShape (Discrete ι)
      ((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R) := by
    apply HomologicalComplex.preservesColimitsOfShape_of_eval
    intro j
    change PreservesColimitsOfShape (Discrete ι)
      ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (Opposite.op ⦋j⦌) ⋙ sigmaConst.obj R)
    infer_instance
  let H := (singularHomologyFunctor (ModuleCat.{u} k) n).obj R
  let C := (singularChainComplexFunctor (ModuleCat.{u} k)).obj R
  let cs : Cofan (fun i => C.obj (TopCat.of (U i))) :=
    Cofan.mk (C.obj (TopCat.of (Σ i, U i)))
      (fun i => C.map (TopCat.sigmaι (fun j => TopCat.of (U j)) i))
  have hcs : IsColimit cs :=
    (Cofan.isColimitMapCoconeEquiv ((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R)
      _ (DifferentialGeometry.TopCat.singularSigmaCofan (fun i => TopCat.of (U i))))
        (isColimitOfPreserves _ (DifferentialGeometry.TopCat.singularSigmaCofanIsColimit
          (fun i => TopCat.of (U i))))
  let hs := (Cofan.isColimitMapCoconeEquiv
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) n) _ cs)
      (isColimitOfPreserves _ hcs)
  have hd : Pairwise (Disjoint on fun i => (U i : Set X)) := by
    intro i j hij
    exact Opens.coe_disjoint.mpr (hU hij)
  let e : (Σ i, U i) ≃ₜ (⨆ i, U i : Opens X) :=
    (DifferentialGeometry.Topology.disjointOpenUnionHomeomorph
      (fun i => (U i : Set X)) (fun i => (U i).isOpen) hd).trans
        (Homeomorph.setCongr (Opens.coe_iSup U).symm)
  let ei : TopCat.of (Σ i, U i) ≅ TopCat.of (⨆ i, U i : Opens X) :=
    TopCat.isoOfHomeo e
  refine IsColimit.ofIsoColimit hs (Cocone.ext (H.mapIso ei) ?_)
  intro j
  change H.map (TopCat.sigmaι (fun i => TopCat.of (U i)) j.as) ≫ H.map ei.hom =
    H.map (TopCat.ofHom ⟨Opens.inclusion (le_iSup U j.as), continuous_inclusion _⟩)
  rw [← H.map_comp]
  congr 1

end DifferentialGeometry.Homology
