/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCohomologyZero
public import Smoothability.Topology.ModuleKroneckerDual
public import Smoothability.Topology.FourManifoldTopEvaluation

/-! # Original unit and fundamental-class endpoint bases for mod-two four-manifold cohomology -/

public section

open CategoryTheory DifferentialGeometry.Topology IndexTheory.Donaldson
noncomputable section
namespace Smoothability
section Zero
variable (X : Type) [TopologicalSpace X] [PathConnectedSpace X]

/-- The dual cycle of the actual unit basis is the original singular point class. -/
theorem singularHomologyDualBasis_zero_eq_point (x : X) (i : PUnit) :
    singularHomologyDualBasis (ZMod 2) 0 (singularModuleZeroBasis (ZMod 2) x) i =
      singularHomologyZeroPoint (ZMod 2) (TopCat.of X) x 1 := by
  let b := singularModuleZeroBasis (ZMod 2) x
  let : Module.Finite (ZMod 2) (singularModuleCohomology (ZMod 2) 0 X) := Module.Finite.of_basis b
  apply (singularModuleHomologyEvaluationEquiv (ZMod 2) 0).injective
  apply b.ext
  intro j
  simp only [singularModuleHomologyEvaluationEquiv_apply]
  change singularModuleEvaluation (ZMod 2) 0 (b j)
    (singularHomologyDualBasis (ZMod 2) 0 b i) = _
  rw [singularHomologyDualBasis_evaluation]
  simp only [b, singularModuleZeroBasis_apply, Subsingleton.elim j i, ↓reduceIte]
  exact (singularModuleOne_evaluation_point (ZMod 2) x 1).symm

end Zero

variable (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X]
  (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)

/-- The normalized original top class is a genuine singleton basis. -/
@[expose] def modTwoTopBasis :
    Module.Basis PUnit (ZMod 2) (singularModuleCohomology (ZMod 2) 4 X) :=
  (Module.Basis.singleton PUnit (ZMod 2)).map (modTwoTopEvaluationEquiv X u hu).symm

/-- The top basis consists of the original normalized top class. -/
theorem modTwoTopBasis_apply (i : PUnit) :
    modTwoTopBasis X u hu i = modTwoTopClass X u hu := by
  simp only [modTwoTopBasis, Module.Basis.map_apply, Module.Basis.singleton_apply, modTwoTopClass]

/-- The actual top basis has the original mod-two fundamental cycle as its dual cycle. -/
theorem singularHomologyDualBasis_top_eq_fundamental (i : PUnit) :
    singularHomologyDualBasis (ZMod 2) 4 (modTwoTopBasis X u hu) i =
      integralHomologyModTwoMap X 4 u := by
  let b := modTwoTopBasis X u hu
  let : Module.Finite (ZMod 2) (singularModuleCohomology (ZMod 2) 4 X) := Module.Finite.of_basis b
  apply (singularModuleHomologyEvaluationEquiv (ZMod 2) 4).injective
  apply b.ext
  intro j
  simp only [singularModuleHomologyEvaluationEquiv_apply]
  change singularModuleEvaluation (ZMod 2) 4 (b j)
    (singularHomologyDualBasis (ZMod 2) 4 b i) = _
  rw [singularHomologyDualBasis_evaluation]
  simp only [b, modTwoTopBasis_apply, Subsingleton.elim j i, ↓reduceIte]
  rw [← modTwoTopEvaluationEquiv_singularEvaluation X u hu]
  exact ((modTwoTopEvaluationEquiv X u hu).apply_symm_apply 1).symm

end Smoothability
