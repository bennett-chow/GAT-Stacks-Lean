/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCohomology
public import Mathlib.LinearAlgebra.Dual.Basis

/-! # Original homology as the dual of finite-dimensional singular cohomology -/

public section

noncomputable section
namespace Smoothability
variable (K : Type) [Field K] (n : ℕ) {X : Type} [TopologicalSpace X]

/-- Finite-dimensional original field cohomology implies finite-dimensional original homology. -/
theorem singularModuleHomology_finite_of_cohomology
    [Module.Finite K (singularModuleCohomology K n X)] :
    Module.Finite K (singularModuleHomology K n X) := by
  have : Module.Finite K (Module.Dual K (singularModuleHomology K n X)) :=
    Module.Finite.equiv (singularModuleEvaluationEquiv n K)
  exact (Module.finite_dual_iff K).mp inferInstance

/-- Actual Kronecker evaluation identifies homology with the dual of finite cohomology. -/
@[expose] def singularModuleHomologyEvaluationEquiv
    [Module.Finite K (singularModuleCohomology K n X)] :
    singularModuleHomology K n X ≃ₗ[K] Module.Dual K (singularModuleCohomology K n X) := by
  have := singularModuleHomology_finite_of_cohomology K n (X := X)
  exact (Module.evalEquiv K (singularModuleHomology K n X)).trans
    (singularModuleEvaluationEquiv n K).dualMap

/-- The reverse finite-dimensional comparison is the original singular Kronecker evaluation. -/
theorem singularModuleHomologyEvaluationEquiv_apply
    [Module.Finite K (singularModuleCohomology K n X)]
    (z : singularModuleHomology K n X) (a : singularModuleCohomology K n X) :
    singularModuleHomologyEvaluationEquiv K n z a = singularModuleEvaluation K n a z := by
  simp only [singularModuleHomologyEvaluationEquiv, LinearEquiv.trans_apply,
    LinearEquiv.dualMap_apply, Module.evalEquiv_apply, Module.Dual.eval_apply,
    singularModuleEvaluationEquiv_apply]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A finite original cohomology basis has an actual Kronecker-dual homology basis. -/
@[expose] def singularHomologyDualBasis (b : Module.Basis ι K (singularModuleCohomology K n X)) :
    Module.Basis ι K (singularModuleHomology K n X) := by
  let : Module.Finite K (singularModuleCohomology K n X) := Module.Finite.of_basis b
  exact b.dualBasis.map (singularModuleHomologyEvaluationEquiv K n).symm

/-- The dual homology basis has the actual Kronecker delta evaluation. -/
theorem singularHomologyDualBasis_evaluation
    (b : Module.Basis ι K (singularModuleCohomology K n X)) (i j : ι) :
    singularModuleEvaluation K n (b j) (singularHomologyDualBasis K n b i) =
      if j = i then 1 else 0 := by
  let : Module.Finite K (singularModuleCohomology K n X) := Module.Finite.of_basis b
  have he := LinearMap.congr_fun
    ((singularModuleHomologyEvaluationEquiv K n).apply_symm_apply (b.dualBasis i)) (b j)
  rw [singularModuleHomologyEvaluationEquiv_apply] at he
  exact he.trans (b.dualBasis_apply_self i j)

/-- Coordinates in the actual dual homology basis are evaluations
of the original cohomology basis. -/
theorem singularHomologyDualBasis_repr
    (b : Module.Basis ι K (singularModuleCohomology K n X))
    (z : singularModuleHomology K n X) (i : ι) :
    (singularHomologyDualBasis K n b).repr z i = singularModuleEvaluation K n (b i) z := by
  let : Module.Finite K (singularModuleCohomology K n X) := Module.Finite.of_basis b
  simp only [singularHomologyDualBasis, Module.Basis.map_repr, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply,
    Module.Basis.dualBasis_repr, singularModuleHomologyEvaluationEquiv_apply]

/-- Every original homology class expands in the actual Kronecker-dual basis. -/
theorem singularHomologyDualBasis_sum
    (b : Module.Basis ι K (singularModuleCohomology K n X)) (z : singularModuleHomology K n X) :
    ∑ i, singularModuleEvaluation K n (b i) z • singularHomologyDualBasis K n b i = z := by
  simpa only [singularHomologyDualBasis_repr] using (singularHomologyDualBasis K n b).sum_repr z

end Smoothability
