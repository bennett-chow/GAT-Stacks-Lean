/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCohomologyUnit
public import TauCeti.AlgebraicTopology.Singular.Reduced

/-! # The actual unit basis of degree-zero cohomology on a path-connected space -/

public section

open CategoryTheory HomologicalComplex AlgebraicTopology
noncomputable section
namespace Smoothability
variable (k : Type) [CommRing k] {X : Type} [TopologicalSpace X]

/-- The original singular point class agrees with the augmentation section from the same chains. -/
theorem singularHomologyZeroPoint_eq_section (x : X) :
    singularHomologyZeroPoint k (TopCat.of X) x =
      TauCeti.singularHomology₀Section (ModuleCat.of k k) (X := TopCat.of X) x := by
  let C := (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)
  let v : ModuleCat.of k k ⟶ C.X 0 :=
    (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x)
  have he : v ≫ inv (C.iCycles 0) = C.liftCycles v 0 (by simp) (by simp) := by
    apply (cancel_mono (C.iCycles 0)).mp
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, liftCycles_i]
  rw [TauCeti.singularHomology₀Section_def, TauCeti.SSet.ιHomology₀_eq]
  exact (Category.assoc v (inv (C.iCycles 0)) (C.homologyπ 0)).symm.trans
    (congrArg (· ≫ C.homologyπ 0) he)

/-- Every original point defines the same actual H0 class in a path-connected space. -/
theorem singularHomologyZeroPoint_eq_of_pathConnected [PathConnectedSpace X] (x y : X) :
    singularHomologyZeroPoint k (TopCat.of X) x = singularHomologyZeroPoint k (TopCat.of X) y := by
  rw [singularHomologyZeroPoint_eq_section, singularHomologyZeroPoint_eq_section]
  apply (cancel_mono ((TopCat.of X).singularHomology₀ε (ModuleCat.of k k))).mp
  rw [TauCeti.singularHomology₀Section_singularHomology₀ε,
    TauCeti.singularHomology₀Section_singularHomology₀ε]

/-- Degree-zero cohomology on a path-connected space is identified by actual point evaluation. -/
@[expose] def singularModuleZeroEvaluationEquiv [PathConnectedSpace X] (x : X) :
    singularModuleCohomology k 0 X ≃ₗ[k] k :=
  LinearEquiv.ofBijective
    ((LinearMap.applyₗ' k (singularHomologyZeroPoint k (TopCat.of X) x 1)).comp
      (singularModuleEvaluation k 0)) (by
        constructor
        · intro a b hab
          apply singularModuleCohomology_zero_ext k
          intro y
          rw [singularHomologyZeroPoint_eq_of_pathConnected k y x]
          exact hab
        · intro r
          refine ⟨r • singularModuleOne k X, ?_⟩
          change singularModuleEvaluation k 0 (r • singularModuleOne k X)
            (singularHomologyZeroPoint k (TopCat.of X) x 1) = r
          rw [map_smul, LinearMap.smul_apply, singularModuleOne_evaluation_point,
            smul_eq_mul, mul_one])

/-- The degree-zero equivalence is the original evaluation at the displayed point class. -/
theorem singularModuleZeroEvaluationEquiv_apply [PathConnectedSpace X] (x : X)
    (a : singularModuleCohomology k 0 X) :
    singularModuleZeroEvaluationEquiv k x a =
      singularModuleEvaluation k 0 a (singularHomologyZeroPoint k (TopCat.of X) x 1) := rfl

/-- The unit is the inverse image of one under original point evaluation. -/
theorem singularModuleZeroEvaluationEquiv_one [PathConnectedSpace X] (x : X) :
    singularModuleZeroEvaluationEquiv k x (singularModuleOne k X) = 1 :=
  singularModuleOne_evaluation_point k x 1

/-- The actual unit spans degree-zero cohomology on every path-connected space. -/
@[expose] def singularModuleZeroBasis [PathConnectedSpace X] (x : X) :
    Module.Basis PUnit k (singularModuleCohomology k 0 X) :=
  (Module.Basis.singleton PUnit k).map (singularModuleZeroEvaluationEquiv k x).symm

/-- The singleton basis consists of the original constant-one class. -/
theorem singularModuleZeroBasis_apply [PathConnectedSpace X] (x : X) (i : PUnit) :
    singularModuleZeroBasis k x i = singularModuleOne k X := by
  apply (singularModuleZeroEvaluationEquiv k x).injective
  simp only [singularModuleZeroBasis, Module.Basis.map_apply, Module.Basis.singleton_apply,
    LinearEquiv.apply_symm_apply, singularModuleZeroEvaluationEquiv_one]

end Smoothability
