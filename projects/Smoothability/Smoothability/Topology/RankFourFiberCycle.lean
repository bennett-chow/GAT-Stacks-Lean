/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.RelativeProductHomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
/-! # Actual normalized relative cycles in a real rank-four fiber. -/
public section
noncomputable section
open CategoryTheory TauCeti
namespace Smoothability

variable (K : Type) [Field K] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (hF : Module.finrank ℝ F = 4)

include hF in
/-- Every actual generating degree-four fiber cohomology class has a normalized
spanning cycle in the original relative singular homology. -/
theorem exists_normalized_rankFourFiberCycle
    (u : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) 4)
    (hu : Submodule.span K ({u} : Set
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) 4)) = ⊤) :
    ∃ z : relativeModuleHomology K (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))) 4,
      relativeModuleEvaluation K (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))) 4 u z = 1 ∧
      Submodule.span K ({z} : Set
        (relativeModuleHomology K (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))) 4)) = ⊤ := by
  let P := TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))
  let e : relativeModuleHomology K P 4 ≃ₗ[K] K :=
    (singularHomologyComplSingletonIsoOfFinrankEq (ModuleCat.of K K)
      (OpenPartialHomeomorph.refl F) (x := 0) (by trivial) (n := 3) hF).toLinearEquiv
  let z₀ := e.symm 1
  have hez : e z₀ = 1 := e.apply_symm_apply 1
  let a := (relativeModuleEvaluationEquiv K P 4).symm e.toLinearMap
  have ha : relativeModuleEvaluation K P 4 a z₀ = 1 := by
    have he := LinearMap.congr_fun
      ((relativeModuleEvaluationEquiv K P 4).apply_symm_apply e.toLinearMap) z₀
    simpa only [relativeModuleEvaluationEquiv_apply, LinearEquiv.coe_coe, hez] using he
  let c := relativeModuleEvaluation K P 4 u z₀
  have hc : c ≠ 0 := by
    intro hzero
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      (show a ∈ Submodule.span K ({u} : Set (P.singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) 4)) by rw [hu]; trivial)
    rw [← hr, map_smul, LinearMap.smul_apply] at ha
    change r • c = 1 at ha
    rw [hzero, smul_zero] at ha
    exact zero_ne_one ha
  let z := c⁻¹ • z₀
  refine ⟨z, ?_, ?_⟩
  · change relativeModuleEvaluation K P 4 u (c⁻¹ • z₀) = 1
    rw [map_smul]
    exact inv_mul_cancel₀ hc
  · apply top_unique
    intro w _
    apply Submodule.mem_span_singleton.mpr
    refine ⟨e w * c, ?_⟩
    apply e.injective
    change e ((e w * c) • (c⁻¹ • z₀)) = e w
    simp only [map_smul, smul_eq_mul, hez, mul_one]
    rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]

include hF in
/-- The original punctured real fiber has no relative homology away from rank four. -/
theorem subsingleton_rankFourFiberHomology (j : ℕ) (hj : j ≠ 4) :
    Subsingleton (relativeModuleHomology K
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))) j) := by
  let := Module.finite_of_finrank_eq_succ hF
  exact ModuleCat.subsingleton_of_isZero
    (isZero_singularHomology_complSingleton_of_ne (ModuleCat.of K K)
      (OpenPartialHomeomorph.refl F) (x := 0) (by trivial) hF hj)

end Smoothability
