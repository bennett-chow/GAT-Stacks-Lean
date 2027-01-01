/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleHomologyCross
public import Smoothability.Topology.ModuleCohomologyVanishing
public import Smoothability.Topology.FourManifoldCohomologyDegrees

/-! # Degree-four product pairings with a simply connected closed four-manifold -/

public section
noncomputable section
open CategoryTheory Limits IndexTheory.Donaldson
open scoped TensorProduct

namespace Smoothability
variable (k : Type) [Field k]

/-- Third homology over a field vanishes on an actual closed simply connected four-manifold. -/
theorem isZero_singularModuleHomology_three_of_fourManifold
    (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace Model4 X] [SimplyConnectedSpace X] :
    IsZero (singularModuleHomology k 3 X) :=
  (singularModuleCohomology_isZero_iff k X 3).mp
    (isZero_singularModuleCohomology_three_of_fourManifold k X)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [CompactSpace X] [ChartedSpace Model4 X] [SimplyConnectedSpace X]

/-- If the first factor is a closed simply connected four-manifold, equality in actual degree-four
product cohomology is detected by bidegrees (0,4), (2,2) and (4,0). The second space is arbitrary;
the first factor's absent odd-degree terms are proved zero on the original homology. -/
theorem singularModuleCohomology_prod_four_ext
    (a b : singularModuleCohomology k 4 (X × Y))
    (h04 : ∀ (c : singularModuleHomology k 0 X) (d : singularModuleHomology k 4 Y),
      singularModuleEvaluation k 4 a (singularModuleHomologyCross k 0 4 4 rfl (c ⊗ₜ[k] d)) =
        singularModuleEvaluation k 4 b (singularModuleHomologyCross k 0 4 4 rfl (c ⊗ₜ[k] d)))
    (h22 : ∀ (c : singularModuleHomology k 2 X) (d : singularModuleHomology k 2 Y),
      singularModuleEvaluation k 4 a (singularModuleHomologyCross k 2 2 4 rfl (c ⊗ₜ[k] d)) =
        singularModuleEvaluation k 4 b (singularModuleHomologyCross k 2 2 4 rfl (c ⊗ₜ[k] d)))
    (h40 : ∀ (c : singularModuleHomology k 4 X) (d : singularModuleHomology k 0 Y),
      singularModuleEvaluation k 4 a (singularModuleHomologyCross k 4 0 4 rfl (c ⊗ₜ[k] d)) =
        singularModuleEvaluation k 4 b (singularModuleHomologyCross k 4 0 4 rfl (c ⊗ₜ[k] d))) :
    a = b := by
  have : Subsingleton (singularModuleHomology k 1 X) := ModuleCat.subsingleton_of_isZero
    (isZero_singularModuleHomology_one_of_simplyConnected k X)
  have : Subsingleton (singularModuleHomology k 3 X) := ModuleCat.subsingleton_of_isZero
    (isZero_singularModuleHomology_three_of_fourManifold k X)
  apply singularModuleCohomology_prod_ext k 4 a b
  intro p q h c d
  have hp : p ≤ 4 := by omega
  interval_cases p
  · have hq : q = 4 := by omega
    subst q
    exact h04 c d
  · have hc : c = 0 := Subsingleton.elim _ _
    rw [hc, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
  · have hq : q = 2 := by omega
    subst q
    exact h22 c d
  · have hc : c = 0 := Subsingleton.elim _ _
    rw [hc, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
  · have hq : q = 0 := by omega
    subst q
    exact h40 c d

variable [T2Space Y] [CompactSpace Y] [ChartedSpace Model4 Y]

/-- In degree six, only the (2,4) and (4,2) pairings survive. The first factor is a closed
simply connected four-manifold and the second is any closed four-manifold. This statement is
about actual cohomology, without presupposing a Steenrod operation or diagonal Thom class. -/
theorem singularModuleCohomology_prod_six_ext
    (a b : singularModuleCohomology k 6 (X × Y))
    (h24 : ∀ (c : singularModuleHomology k 2 X) (d : singularModuleHomology k 4 Y),
      singularModuleEvaluation k 6 a (singularModuleHomologyCross k 2 4 6 rfl (c ⊗ₜ[k] d)) =
        singularModuleEvaluation k 6 b (singularModuleHomologyCross k 2 4 6 rfl (c ⊗ₜ[k] d)))
    (h42 : ∀ (c : singularModuleHomology k 4 X) (d : singularModuleHomology k 2 Y),
      singularModuleEvaluation k 6 a (singularModuleHomologyCross k 4 2 6 rfl (c ⊗ₜ[k] d)) =
        singularModuleEvaluation k 6 b (singularModuleHomologyCross k 4 2 6 rfl (c ⊗ₜ[k] d))) :
    a = b := by
  have : Subsingleton (singularModuleHomology k 1 X) := ModuleCat.subsingleton_of_isZero
    (isZero_singularModuleHomology_one_of_simplyConnected k X)
  have : Subsingleton (singularModuleHomology k 3 X) := ModuleCat.subsingleton_of_isZero
    (isZero_singularModuleHomology_three_of_fourManifold k X)
  have habove (n : ℕ) (hn : 4 < n) : Subsingleton (singularModuleHomology k n X) :=
    ModuleCat.subsingleton_of_isZero ((singularModuleCohomology_isZero_iff k X n).mp
      (isZero_singularModuleCohomology_of_finrank_lt k X Model4
        (by simpa only [Model4, finrank_euclideanSpace_fin] using hn)))
  have : Subsingleton (singularModuleHomology k 6 Y) := ModuleCat.subsingleton_of_isZero
    ((singularModuleCohomology_isZero_iff k Y 6).mp
      (isZero_singularModuleCohomology_of_finrank_lt k Y Model4
        (by simp only [Model4, finrank_euclideanSpace_fin]; omega)))
  apply singularModuleCohomology_prod_ext k 6 a b
  intro p q h c d
  have hp : p ≤ 6 := by omega
  interval_cases p
  · have hq : q = 6 := by omega
    subst q
    have hd : d = 0 := Subsingleton.elim _ _
    rw [hd, TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
  · have hc : c = 0 := Subsingleton.elim _ _
    rw [hc, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
  · have hq : q = 4 := by omega
    subst q
    exact h24 c d
  · have hc : c = 0 := Subsingleton.elim _ _
    rw [hc, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
  · have hq : q = 2 := by omega
    subst q
    exact h42 c d
  · have := habove 5 (by decide)
    have hc : c = 0 := Subsingleton.elim _ _
    rw [hc, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
  · have := habove 6 (by decide)
    have hc : c = 0 := Subsingleton.elim _ _
    rw [hc, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]

end Smoothability
