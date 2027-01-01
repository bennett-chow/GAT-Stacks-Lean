/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntegralRankOnePrimitive
public import IndexTheory.Donaldson.IntegralEvaluation

/-! # Unit evaluation for actual integral generators in degree two -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

/-- An integral automorphism sends the integer generator to one or minus one. -/
theorem integerLinearEquiv_one (e : ℤ ≃ₗ[ℤ] ℤ) : e 1 = 1 ∨ e 1 = -1 := by
  have he : e 1 * e.symm 1 = 1 := by
    calc
      _ = e.symm 1 * e 1 := mul_comm _ _
      _ = e (e.symm 1 • (1 : ℤ)) := (map_zsmul e _ _).symm
      _ = 1 := by rw [smul_eq_mul, mul_one, e.apply_symm_apply]
  exact Int.eq_one_or_neg_one_of_mul_eq_one he

/-- Two integral coordinates on a cyclic module differ by a sign on a normalized generator. -/
theorem integerLinearEquiv_generator
    {M : Type*} [AddCommGroup M] [Module ℤ M] (e f : M ≃ₗ[ℤ] ℤ)
    (a : M) (ha : e a = 1) : f a = 1 ∨ f a = -1 := by
  have he : e.symm 1 = a := e.symm_apply_eq.mpr ha.symm
  simpa only [LinearEquiv.trans_apply, he] using integerLinearEquiv_one (e.symm.trans f)

variable (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X]

/-- The actual integral evaluation, expressed in a specified integral homology coordinate. -/
@[expose] def integralEvaluationCoordinate (e : integralSingularHomology 2 X ≃ₗ[ℤ] ℤ) :
    integralSingularCohomology 2 X ≃ₗ[ℤ] ℤ :=
  (integralEvaluationTwoEquiv (X := X)).trans
    ((LinearEquiv.arrowCongr e (LinearEquiv.refl ℤ ℤ)).trans
      (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ))

/-- This coordinate is evaluation on the original homology generator. -/
theorem integralEvaluationCoordinate_apply (e : integralSingularHomology 2 X ≃ₗ[ℤ] ℤ)
    (a : integralSingularCohomology 2 X) :
    integralEvaluationCoordinate X e a = capEvaluation 2 a (e.symm 1) := by
  simp only [integralEvaluationCoordinate, LinearEquiv.trans_apply,
    LinearEquiv.arrowCongr_apply, LinearEquiv.refl_apply,
    LinearMap.ringLmapEquivSelf_apply, integralEvaluationTwoEquiv_apply]

/-- Normalized integral cohomology and homology generators evaluate to a unit. -/
theorem integralEvaluation_generators
    (e : integralSingularCohomology 2 X ≃ₗ[ℤ] ℤ)
    (f : integralSingularHomology 2 X ≃ₗ[ℤ] ℤ)
    (a : integralSingularCohomology 2 X) (c : integralSingularHomology 2 X)
    (ha : e a = 1) (hc : f c = 1) :
    capEvaluation 2 a c = 1 ∨ capEvaluation 2 a c = -1 := by
  have h := integerLinearEquiv_generator e (integralEvaluationCoordinate X f) a ha
  rw [integralEvaluationCoordinate_apply, f.symm_apply_eq.mpr hc.symm] at h
  exact h

end Smoothability
