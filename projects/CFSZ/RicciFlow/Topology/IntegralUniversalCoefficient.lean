/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RicciFlow contributors
-/
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import Mathlib.Algebra.EuclideanDomain.Int
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainMaps

/-!
# Integral cohomological UCT on the original DifferentialGeometry cochains

The cochain isomorphism preserves the actual differential and uses the same singular chains.
The induced UCT decomposition is an additive equivalence and is not asserted to be natural.
The final UCT adapter currently handles spaces in `Type`; the cochain isomorphism is universe
polymorphic. TauCeti's topological UCT places the space and coefficient ring in one universe.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace DifferentialGeometry.Topology
universe u

/-- Convert linear-function cochains to categorical-morphism cochains degree by degree. -/
def integralCochainsIsoTauCeti (X : Type u) [TopologicalSpace X] :
    integralSingularCochains X ≅
      (TopCat.of X).singularCochainComplex integralSingularCoefficients.{u} ℤ
        integralSingularCoefficients.{u} :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (ModuleCat.homLinearEquiv (R := ℤ)
      (M := (integralSingularChains X).X n)
      (N := integralSingularCoefficients.{u}) (S := ℤ)).symm.toModuleIso)
    (by
      intro i j hij
      ext f
      rfl)

/-- The representation conversion commutes with pullback by the original continuous map. -/
theorem integralCochainsIsoTauCeti_natural {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    integralSingularCochainMap f ≫ (integralCochainsIsoTauCeti X).hom =
      (integralCochainsIsoTauCeti Y).hom ≫
        TopCat.singularCochainComplexMap (R := integralSingularCoefficients.{u})
          (k := ℤ) (M := integralSingularCoefficients.{u}) (TopCat.ofHom f) := by
  ext n : 1
  ext g
  rfl

/-- The induced isomorphism on the cohomology of the original complexes. -/
def integralCohomologyIsoTauCeti (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  HomologicalComplex.homologyMapIso (integralCochainsIsoTauCeti X) n

/-- Full integral UCT, including the Ext term, on the actual upstream cohomology. -/
def integralCohomologyUCTEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    integralSingularCohomology (n + 1) X ≃+
      CategoryTheory.Abelian.Ext (integralSingularHomology n X)
        integralSingularCoefficients 1 ×
      (integralSingularHomology (n + 1) X →ₗ[ℤ] integralSingularCoefficients) :=
  by
    let E := (TopCat.of X).singularUniversalCoefficientEquiv
      integralSingularCoefficients integralSingularCoefficients n
    let eAdd : _ ≃+ _ := { E.toEquiv with map_add' := E.map_add }
    exact (integralCohomologyIsoTauCeti X (n + 1)).toLinearEquiv.toAddEquiv.trans
      (eAdd.trans
        (AddEquiv.prodCongr (AddEquiv.refl _) (ModuleCat.homLinearEquiv (S := ℤ)).toAddEquiv))

end DifferentialGeometry.Topology
