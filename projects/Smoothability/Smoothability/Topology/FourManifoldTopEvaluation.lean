/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.FourManifoldCohomologyDegrees
public import Smoothability.Topology.IntegralChainsCoefficientEvaluation
public import Mathlib.Algebra.Module.ZMod

/-! # Top cohomology normalized by the actual integral fundamental class -/

public section
noncomputable section
open CategoryTheory Limits DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability
variable (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X]
  (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)

/-- Top ordinary cohomology with ring coefficients is normalized by evaluation on the specified
actual integral fundamental class, as an equivalence of underlying integral modules. -/
@[expose] def topCoefficientEvaluationEquiv (k : Type) [CommRing k] :
    singularModuleCohomology k 4 X ≃ₗ[ℤ] k := by
  let e : ℤ ≃ₗ[ℤ] singularModuleHomology ℤ 4 X :=
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ (integralSingularHomology 4 X) u)
      (by
        have he : ⇑(LinearMap.toSpanSingleton ℤ (integralSingularHomology 4 X) u) =
            fun k : ℤ => k • u := by
          funext k
          exact (LinearMap.toSpanSingleton_apply ℤ (integralSingularHomology 4 X) u k).trans
            (Int.cast_smul_eq_zsmul ℤ k u)
        rw [he]
        exact absolute_generator_of_local_generators (E := Model4) 4
          (by simp only [Model4, finrank_euclideanSpace_fin, le_refl]) u hu
            (Classical.arbitrary X))).trans (integralSingularHomologyModuleEquiv 4 X)
  have := integralHomologyThree_subsingleton (M := X)
  have : Subsingleton (singularModuleHomology ℤ 3 X) :=
    (integralSingularHomologyModuleEquiv 3 X).surjective.subsingleton
  have : Projective (singularModuleHomology ℤ 3 X) :=
    (ModuleCat.isZero_of_subsingleton (singularModuleHomology ℤ 3 X)).projective
  exact (integralCoefficientEvaluationEquiv k X 3).trans
    ((LinearEquiv.arrowCongr e.symm
      (LinearEquiv.refl ℤ k)).trans (LinearMap.ringLmapEquivSelf ℤ ℤ k))

/-- The top coordinate is the actual integral-chain coefficient evaluation on the original
fundamental class. No sign or generator is selected independently of that class. -/
theorem topCoefficientEvaluationEquiv_apply (k : Type) [CommRing k]
    (a : singularModuleCohomology k 4 X) :
    topCoefficientEvaluationEquiv X u hu k a =
      integralCoefficientEvaluation k X 4 a (integralSingularHomologyModuleEquiv 4 X u) := by
  simp only [topCoefficientEvaluationEquiv, LinearEquiv.trans_apply,
    LinearMap.ringLmapEquivSelf_apply, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm,
    LinearEquiv.refl_apply, integralCoefficientEvaluationEquiv, LinearEquiv.ofBijective_apply,
    LinearMap.toSpanSingleton_apply_one]

/-- Actual evaluation on the coefficient image of the integral fundamental class is linear
and bijective over the coefficient ring itself. This includes nonflat coefficient rings. -/
@[expose] def topSingularEvaluationEquiv (k : Type) [CommRing k] :
    singularModuleCohomology k 4 X ≃ₗ[k] k :=
  LinearEquiv.ofBijective
    ((LinearMap.applyₗ (singularHomologyIntegerCast k X 4
      (integralSingularHomologyModuleEquiv 4 X u))).comp (singularModuleEvaluation k 4)) (by
        have he : (fun a : singularModuleCohomology k 4 X =>
            singularModuleEvaluation k 4 a (singularHomologyIntegerCast k X 4
              (integralSingularHomologyModuleEquiv 4 X u))) =
            topCoefficientEvaluationEquiv X u hu k := by
          funext a
          exact (integralCoefficientEvaluation_eq_singularModuleEvaluation k X 4 a _).symm.trans
            (topCoefficientEvaluationEquiv_apply X u hu k a).symm
        change Function.Bijective (fun a : singularModuleCohomology k 4 X =>
          singularModuleEvaluation k 4 a (singularHomologyIntegerCast k X 4
            (integralSingularHomologyModuleEquiv 4 X u)))
        rw [he]
        exact (topCoefficientEvaluationEquiv X u hu k).bijective)

/-- The coefficient-ring linear coordinate is actual evaluation on the original changed cycle. -/
theorem topSingularEvaluationEquiv_apply (k : Type) [CommRing k]
    (a : singularModuleCohomology k 4 X) :
    topSingularEvaluationEquiv X u hu k a = singularModuleEvaluation k 4 a
      (singularHomologyIntegerCast k X 4 (integralSingularHomologyModuleEquiv 4 X u)) := rfl

include hu in
/-- The actual fundamental class remains nonzero after change to any nontrivial coefficient ring. -/
theorem singularHomologyIntegerCast_fundamental_ne_zero (k : Type) [CommRing k] [Nontrivial k] :
    singularHomologyIntegerCast k X 4 (integralSingularHomologyModuleEquiv 4 X u) ≠ 0 := by
  intro hz
  have he := (topSingularEvaluationEquiv X u hu k).apply_symm_apply 1
  rw [topSingularEvaluationEquiv_apply, hz, map_zero] at he
  exact zero_ne_one he

/-- Over mod-two coefficients the same actual evaluation is a linear equivalence over ZMod 2. -/
@[expose] def modTwoTopEvaluationEquiv :
    singularModuleCohomology (ZMod 2) 4 X ≃ₗ[ZMod 2] ZMod 2 :=
  LinearEquiv.ofBijective
    ((topCoefficientEvaluationEquiv X u hu (ZMod 2)).toAddMonoidHom.toZModLinearMap 2)
    (topCoefficientEvaluationEquiv X u hu (ZMod 2)).bijective

/-- The mod-two linear equivalence retains the same original fundamental-class evaluation. -/
theorem modTwoTopEvaluationEquiv_apply (a : singularModuleCohomology (ZMod 2) 4 X) :
    modTwoTopEvaluationEquiv X u hu a = integralCoefficientEvaluation (ZMod 2) X 4 a
      (integralSingularHomologyModuleEquiv 4 X u) :=
  topCoefficientEvaluationEquiv_apply X u hu (ZMod 2) a

/-- The mod-two top coordinate is also ordinary singular evaluation on the coefficient image
of the original integral fundamental class. -/
theorem modTwoTopEvaluationEquiv_singularEvaluation
    (a : singularModuleCohomology (ZMod 2) 4 X) :
    modTwoTopEvaluationEquiv X u hu a =
      singularModuleEvaluation (ZMod 2) 4 a (integralHomologyModTwoMap X 4 u) :=
  (modTwoTopEvaluationEquiv_apply X u hu a).trans
    (integralCoefficientEvaluation_eq_singularModuleEvaluation (ZMod 2) X 4 a _)

/-- The normalized top mod-two class evaluates to one on the original fundamental class. -/
@[expose] def modTwoTopClass : singularModuleCohomology (ZMod 2) 4 X :=
  (modTwoTopEvaluationEquiv X u hu).symm 1

/-- The defining normalization is an actual evaluation identity in the original cohomology. -/
theorem modTwoTopClass_evaluation :
    integralCoefficientEvaluation (ZMod 2) X 4 (modTwoTopClass X u hu)
      (integralSingularHomologyModuleEquiv 4 X u) = 1 := by
  rw [← modTwoTopEvaluationEquiv_apply X u hu]
  exact (modTwoTopEvaluationEquiv X u hu).apply_symm_apply 1

/-- The normalized top class is nonzero in the original mod-two cohomology. -/
theorem modTwoTopClass_ne_zero : modTwoTopClass X u hu ≠ 0 := by
  intro hz
  have he := modTwoTopClass_evaluation X u hu
  rw [hz, map_zero, LinearMap.zero_apply] at he
  exact one_ne_zero he.symm

/-- The normalized mod-two top class is independent of the integral orientation choice. -/
theorem modTwoTopClass_independent (v : integralSingularHomology 4 X)
    (hv : IsFundamentalClass4 v) : modTwoTopClass X u hu = modTwoTopClass X v hv := by
  rcases fundamentalClass4_eq_or_eq_neg u v hu hv with rfl | rfl
  · rfl
  · apply (modTwoTopEvaluationEquiv X u hu).injective
    simp only [modTwoTopEvaluationEquiv_apply]
    rw [modTwoTopClass_evaluation]
    have he := modTwoTopClass_evaluation X (-u) hv
    simp only [map_neg, ZMod.neg_eq_self_mod_two] at he
    exact he.symm

/-- Top mod-two cohomology of the original closed simply connected four-manifold has rank one. -/
theorem modTwoTopCohomology_finrank :
    Module.finrank (ZMod 2) (singularModuleCohomology (ZMod 2) 4 X) = 1 := by
  obtain ⟨u, hu⟩ := exists_fundamentalClass4 X
  rw [(modTwoTopEvaluationEquiv X u hu).finrank_eq]
  exact Module.finrank_self _

end Smoothability
