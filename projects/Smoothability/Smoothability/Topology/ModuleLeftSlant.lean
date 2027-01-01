/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCrossPairing
public import Smoothability.Topology.ModuleSlantPoint

/-! # Left slant against original singular cycles -/

public section

open scoped TensorProduct
noncomputable section
namespace Smoothability
variable (K : Type) [Field K] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Left slant is determined by the actual evaluation on the original shuffle cross product. -/
@[expose] def singularModuleLeftSlant (p q n : ℕ) (h : p + q = n)
    (z : singularModuleHomology K p X) (u : singularModuleCohomology K n (X × Y)) :
    singularModuleCohomology K q Y :=
  (singularModuleEvaluationEquiv q K).symm
    ((singularModuleEvaluation K n u).comp ((singularModuleHomologyCross K p q n h).comp
      (TensorProduct.mk K (singularModuleHomology K p X) (singularModuleHomology K q Y) z)))

/-- Left slant retains the original evaluation identity with the cycle in the first factor. -/
theorem singularModuleLeftSlant_evaluation (p q n : ℕ) (h : p + q = n)
    (z : singularModuleHomology K p X) (u : singularModuleCohomology K n (X × Y))
    (c : singularModuleHomology K q Y) :
    singularModuleEvaluation K q (singularModuleLeftSlant K p q n h z u) c =
      singularModuleEvaluation K n u (singularModuleHomologyCross K p q n h (z ⊗ₜ[K] c)) := by
  rw [← singularModuleEvaluationEquiv_apply]
  exact LinearMap.congr_fun ((singularModuleEvaluationEquiv q K).apply_symm_apply _) c

/-- Left slant of an actual external product scales its second factor by the first evaluation. -/
theorem singularModuleLeftSlant_cross (p q n : ℕ) (h : p + q = n)
    (z : singularModuleHomology K p X)
    (a : singularModuleCohomology K p X) (b : singularModuleCohomology K q Y) :
    singularModuleLeftSlant K p q n h z (singularModuleCross K p q n h a b) =
      singularModuleEvaluation K p a z • b := by
  apply (singularModuleEvaluationEquiv q K).injective
  ext c
  simp only [singularModuleEvaluationEquiv_apply, singularModuleLeftSlant_evaluation,
    singularModuleEvaluation_cross, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Left slant kills external products in a different first-factor degree. -/
theorem singularModuleLeftSlant_cross_of_ne (p q i j n : ℕ)
    (h : p + q = n) (hij : i + j = n) (hne : p ≠ i)
    (z : singularModuleHomology K p X)
    (a : singularModuleCohomology K i X) (b : singularModuleCohomology K j Y) :
    singularModuleLeftSlant K p q n h z (singularModuleCross K i j n hij a b) = 0 := by
  apply (singularModuleEvaluationEquiv q K).injective
  ext c
  simp only [singularModuleEvaluationEquiv_apply, singularModuleLeftSlant_evaluation,
    map_zero, LinearMap.zero_apply]
  exact singularModuleEvaluation_cross_of_ne K i j p q n hij h hne a b z c

/-- Left slant by an original point class is the actual pullback to that point fibre. -/
theorem singularModuleLeftSlant_point (n : ℕ) (x : X)
    (u : singularModuleCohomology K n (X × Y)) :
    singularModuleLeftSlant K 0 n n (Nat.zero_add n)
      (singularHomologyZeroPoint K (TopCat.of X) x 1) u =
    singularModuleCohomologyMap K n ((ContinuousMap.const Y x).prodMk (.id Y)) u := by
  apply (singularModuleEvaluationEquiv n K).injective
  ext c
  simp only [singularModuleEvaluationEquiv_apply, singularModuleLeftSlant_evaluation]
  exact (singularModuleSlant_evaluation K 0 n n (Nat.zero_add n) u c
    (singularHomologyZeroPoint K (TopCat.of X) x 1)).symm.trans
      (singularModuleSlant_point_evaluation K n u c x)

end Smoothability
