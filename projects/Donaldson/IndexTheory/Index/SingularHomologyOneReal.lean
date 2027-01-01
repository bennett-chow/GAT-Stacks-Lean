import DifferentialGeometry.Topology.Homology.FieldPathCones
import Mathlib.Tactic.Linter

/-!
# Real singular `H₁` of a simply connected space vanishes, with `ULift ℝ` coefficients

`DifferentialGeometry.Topology.fieldSingularHomology_one_subsingleton` gives `H₁(X; k) = 0` for a
simply connected `X` and a field `k`, using Mathlib's singular homology functor with coefficient
module `ModuleCat.of k k`. The smooth-to-continuous comparison of `IndexTheory.DeRham` lands in the
same functor with coefficients `ULift ℝ`, so we transport along `ULift.moduleEquiv`. This file
imports only DG and Mathlib, which keeps the instance search for the singular homology functor
cheap.
-/
noncomputable section
namespace IndexTheory.Index.SingularHomologyOneReal

open CategoryTheory AlgebraicTopology

/-- Singular `H₁` of a simply connected space with coefficients `ULift ℝ` vanishes. -/
theorem singularHomology_one_ulift_subsingleton (X : Type) [TopologicalSpace X]
    [SimplyConnectedSpace X] :
    Subsingleton (((singularHomologyFunctor (ModuleCat ℝ) 1).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of X)) := by
  let e : ModuleCat.of ℝ (ULift.{0} ℝ) ≅ ModuleCat.of ℝ ℝ :=
    (ULift.moduleEquiv (R := ℝ) (M := ℝ)).toModuleIso
  have := DifferentialGeometry.Topology.fieldSingularHomology_one_subsingleton (k := ℝ) (X := X)
  exact (((singularHomologyFunctor (ModuleCat ℝ) 1).mapIso e).app
    (TopCat.of X)).toLinearEquiv.injective.subsingleton

end IndexTheory.Index.SingularHomologyOneReal
#lint- only unusedArguments simpNF checkType synTaut
