import DifferentialGeometry.Topology.Homology.Relative
import DifferentialGeometry.Topology.Homology.SingularPair

/-! # Comparison of the two canonical singular relative chain complexes

The donor's cokernel model and Mathlib's simplicial-pair model are canonically isomorphic.
The isomorphism commutes with the projections from absolute chains and homology.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DifferentialGeometry.Homology

universe u

variable (X : TopCat.{u}) (A : Set X) {k : Type u} [Ring k] (R : ModuleCat.{u} k)

/-- The canonical isomorphism from the cokernel model to the singular simplicial-pair model. -/
def relativeChainComplexSingularPairIso :
    relativeChainComplex X A R ≅ (Topology.SingularPair.pair X A).chainComplex R :=
  (cokernelIsCokernel (relativeInclusion X A R)).coconePointUniqueUpToIso
    ((Topology.SingularPair.pair X A).isColimitCokernelCoforkChainComplex R)

theorem relativeProjection_singularPairIso_hom :
    relativeProjection X A R ≫ (relativeChainComplexSingularPairIso X A R).hom =
      (Topology.SingularPair.pair X A).chainComplexπ R :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (relativeInclusion X A R))
    ((Topology.SingularPair.pair X A).isColimitCokernelCoforkChainComplex R)
    WalkingParallelPair.one

theorem relativeProjection_singularPairIso_inv :
    (Topology.SingularPair.pair X A).chainComplexπ R ≫
        (relativeChainComplexSingularPairIso X A R).inv = relativeProjection X A R := by
  calc
    _ = (relativeProjection X A R ≫ (relativeChainComplexSingularPairIso X A R).hom) ≫
        (relativeChainComplexSingularPairIso X A R).inv :=
      congrArg (fun f => f ≫ (relativeChainComplexSingularPairIso X A R).inv)
        (relativeProjection_singularPairIso_hom X A R).symm
    _ = relativeProjection X A R := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The canonical comparison of the cokernel and simplicial-pair models of relative homology. -/
def relativeHomologySingularPairIso (n : ℕ) :
    relativeHomology X A R n ≅
      (Topology.SingularPair.pair X A).homology (C := ModuleCat.{u} k) R n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) n).mapIso
    (relativeChainComplexSingularPairIso X A R)

theorem homologyProjection_singularPairIso_hom (n : ℕ) :
    HomologicalComplex.homologyMap (relativeProjection X A R) n ≫
        (relativeHomologySingularPairIso X A R n).hom =
      (Topology.SingularPair.pair X A).homologyπ R n := by
  change HomologicalComplex.homologyMap (relativeProjection X A R) n ≫
    HomologicalComplex.homologyMap (relativeChainComplexSingularPairIso X A R).hom n = _
  rw [← HomologicalComplex.homologyMap_comp, relativeProjection_singularPairIso_hom]
  rfl

theorem homologyProjection_singularPairIso_inv (n : ℕ) :
    (Topology.SingularPair.pair X A).homologyπ R n ≫
        (relativeHomologySingularPairIso X A R n).inv =
      HomologicalComplex.homologyMap (relativeProjection X A R) n := by
  change HomologicalComplex.homologyMap
    ((Topology.SingularPair.pair X A).chainComplexπ R) n ≫
      HomologicalComplex.homologyMap (relativeChainComplexSingularPairIso X A R).inv n = _
  rw [← HomologicalComplex.homologyMap_comp, relativeProjection_singularPairIso_inv]
  rfl

end DifferentialGeometry.Homology
