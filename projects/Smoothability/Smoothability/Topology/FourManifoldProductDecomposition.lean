/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleProductComponent
public import Smoothability.Topology.FourManifoldProductCohomology

/-! # Degree-four product decomposition in the original singular cohomology -/

public section

open IndexTheory.Donaldson
noncomputable section
namespace Smoothability
variable (K : Type) [Field K] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [CompactSpace X] [ChartedSpace Model4 X] [SimplyConnectedSpace X]
  {ι₀ ι₂ ι₄ : Type} [Fintype ι₀] [Fintype ι₂] [Fintype ι₄]
  [DecidableEq ι₀] [DecidableEq ι₂] [DecidableEq ι₄]

/-- Genuine finite bases in degrees zero, two and four reconstruct every original product class.
Each coefficient is the actual left slant against the corresponding Kronecker-dual cycle. -/
theorem singularModuleCohomology_prod_four_decomposition
    (b₀ : Module.Basis ι₀ K (singularModuleCohomology K 0 X))
    (b₂ : Module.Basis ι₂ K (singularModuleCohomology K 2 X))
    (b₄ : Module.Basis ι₄ K (singularModuleCohomology K 4 X))
    (u : singularModuleCohomology K 4 (X × Y)) :
    u = singularModuleProductComponent K 0 4 4 rfl b₀ u +
      singularModuleProductComponent K 2 2 4 rfl b₂ u +
      singularModuleProductComponent K 4 0 4 rfl b₄ u := by
  apply singularModuleCohomology_prod_four_ext K
  · intro c d
    simp only [map_add, LinearMap.add_apply, singularModuleProductComponent_evaluation,
      singularModuleProductComponent_evaluation_of_ne K 2 2 0 4 4 rfl rfl (by decide),
      singularModuleProductComponent_evaluation_of_ne K 4 0 0 4 4 rfl rfl (by decide),
      add_zero]
  · intro c d
    simp only [map_add, LinearMap.add_apply, singularModuleProductComponent_evaluation,
      singularModuleProductComponent_evaluation_of_ne K 0 4 2 2 4 rfl rfl (by decide),
      singularModuleProductComponent_evaluation_of_ne K 4 0 2 2 4 rfl rfl (by decide),
      zero_add, add_zero]
  · intro c d
    simp only [map_add, LinearMap.add_apply, singularModuleProductComponent_evaluation,
      singularModuleProductComponent_evaluation_of_ne K 0 4 4 0 4 rfl rfl (by decide),
      singularModuleProductComponent_evaluation_of_ne K 2 2 4 0 4 rfl rfl (by decide),
      zero_add]

end Smoothability
