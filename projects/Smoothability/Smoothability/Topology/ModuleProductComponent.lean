/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleKroneckerDual
public import Smoothability.Topology.ModuleLeftSlant

/-! # Actual bidegree components reconstructed from a finite original cohomology basis -/

public section

open scoped TensorProduct
noncomputable section
namespace Smoothability
variable (K : Type) [Field K] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The actual bidegree component, using a genuine basis and its original Kronecker-dual cycles. -/
@[expose] def singularModuleProductComponent (p q n : ℕ) (h : p + q = n)
    (b : Module.Basis ι K (singularModuleCohomology K p X))
    (u : singularModuleCohomology K n (X × Y)) : singularModuleCohomology K n (X × Y) :=
  ∑ i, singularModuleCross K p q n h (b i)
    (singularModuleLeftSlant K p q n h (singularHomologyDualBasis K p b i) u)

/-- The reconstructed component has exactly the original evaluations in its bidegree. -/
theorem singularModuleProductComponent_evaluation (p q n : ℕ) (h : p + q = n)
    (b : Module.Basis ι K (singularModuleCohomology K p X))
    (u : singularModuleCohomology K n (X × Y))
    (c : singularModuleHomology K p X) (d : singularModuleHomology K q Y) :
    singularModuleEvaluation K n (singularModuleProductComponent K p q n h b u)
      (singularModuleHomologyCross K p q n h (c ⊗ₜ[K] d)) =
    singularModuleEvaluation K n u (singularModuleHomologyCross K p q n h (c ⊗ₜ[K] d)) := by
  simp only [singularModuleProductComponent, map_sum, LinearMap.sum_apply,
    singularModuleEvaluation_cross, singularModuleLeftSlant_evaluation]
  let f : singularModuleHomology K p X →ₗ[K] K :=
    (singularModuleEvaluation K n u).comp ((singularModuleHomologyCross K p q n h).comp
      ((TensorProduct.mk K (singularModuleHomology K p X)
        (singularModuleHomology K q Y)).flip d))
  have he := congrArg f (singularHomologyDualBasis_sum K p b c)
  simpa only [map_sum, map_smul, smul_eq_mul, f, LinearMap.comp_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply] using he

/-- The reconstructed component vanishes on all different actual homological bidegrees. -/
theorem singularModuleProductComponent_evaluation_of_ne (p q i j n : ℕ)
    (h : p + q = n) (hij : i + j = n) (hip : i ≠ p)
    (b : Module.Basis ι K (singularModuleCohomology K p X))
    (u : singularModuleCohomology K n (X × Y))
    (c : singularModuleHomology K i X) (d : singularModuleHomology K j Y) :
    singularModuleEvaluation K n (singularModuleProductComponent K p q n h b u)
      (singularModuleHomologyCross K i j n hij (c ⊗ₜ[K] d)) = 0 := by
  simp only [singularModuleProductComponent, map_sum, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  exact singularModuleEvaluation_cross_of_ne K p q i j n h hij hip _ _ c d

end Smoothability
