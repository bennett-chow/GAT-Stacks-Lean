/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleSlant
public import Smoothability.Topology.ModuleCohomologyUnit

/-! # Actual point-fibre evaluations characterize degree-zero slant products -/

public section

open CategoryTheory AlgebraicTopology
noncomputable section
namespace Smoothability
variable (k : Type) [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restriction to a point in the first factor is the actual external product with its unit. -/
theorem singularModuleCohomologyMap_point_prod (n : ℕ)
    (u : singularModuleCohomology k n (X × Y)) (x : X) :
    singularModuleCohomologyMap k n
      ((ContinuousMap.const PUnit x).prodMap (ContinuousMap.id Y)) u =
    singularModuleCross k 0 n n (Nat.zero_add n) (singularModuleOne k PUnit)
      (singularModuleCohomologyMap k n ((ContinuousMap.const Y x).prodMk (.id Y)) u) := by
  rw [singularModuleCross_apply, singularModuleCohomologyMap_one,
    singularModuleCup_one_left]
  exact LinearMap.congr_fun (singularModuleCohomologyMap_comp k n
    (ContinuousMap.snd : C(PUnit × Y, Y)) ((ContinuousMap.const Y x).prodMk (.id Y))) u

end Smoothability
namespace Smoothability
variable (K : Type) [Field K] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Evaluation of degree-zero slant at an original point equals evaluation on its actual fibre. -/
theorem singularModuleSlant_point_evaluation (n : ℕ)
    (u : singularModuleCohomology K n (X × Y)) (z : singularModuleHomology K n Y) (x : X) :
    singularModuleEvaluation K 0 (singularModuleSlant K 0 n n (Nat.zero_add n) u z)
      (singularHomologyZeroPoint K (TopCat.of X) x 1) =
    singularModuleEvaluation K n
      (singularModuleCohomologyMap K n ((ContinuousMap.const Y x).prodMk (.id Y)) u) z := by
  have hn := singularModuleSlant_natural K (ContinuousMap.const PUnit x) (.id Y)
    0 n n (Nat.zero_add n) u z
  have hid : singularModuleHomologyMap K n (ContinuousMap.id Y) z = z :=
    ConcreteCategory.congr_hom
      (((singularHomologyFunctor (ModuleCat.{0} K) n).obj (ModuleCat.of K K)).map_id
        (TopCat.of Y)) z
  have hp : singularModuleHomologyMap K 0 (ContinuousMap.const PUnit x)
      (singularHomologyZeroPoint K (TopCat.of PUnit) PUnit.unit 1) =
      singularHomologyZeroPoint K (TopCat.of X) x 1 :=
    ConcreteCategory.congr_hom (singularHomologyZeroPoint_naturality K (TopCat.of PUnit)
      (TopCat.ofHom (ContinuousMap.const PUnit x)) PUnit.unit) 1
  rw [hid, singularModuleCohomologyMap_point_prod, singularModuleSlant_cross] at hn
  have he := congrArg (fun a ↦ singularModuleEvaluation K 0 a
    (singularHomologyZeroPoint K (TopCat.of PUnit) PUnit.unit 1)) hn
  rw [map_smul, LinearMap.smul_apply, singularModuleOne_evaluation_point,
    smul_eq_mul, mul_one, singularModuleEvaluation_natural K 0, hp] at he
  exact he.symm

/-- Slant by a cycle is the actual unit class if all original point fibres evaluate to one. -/
theorem singularModuleSlant_eq_one_of_point_evaluation (n : ℕ)
    (u : singularModuleCohomology K n (X × Y)) (z : singularModuleHomology K n Y)
    (h : ∀ x : X, singularModuleEvaluation K n
      (singularModuleCohomologyMap K n ((ContinuousMap.const Y x).prodMk (.id Y)) u) z = 1) :
    singularModuleSlant K 0 n n (Nat.zero_add n) u z = singularModuleOne K X := by
  apply singularModuleCohomology_zero_ext K
  intro x
  rw [singularModuleSlant_point_evaluation, h x, singularModuleOne_evaluation_point]

end Smoothability
