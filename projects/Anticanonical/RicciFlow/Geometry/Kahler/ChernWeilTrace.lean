/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.RingTheory.Complex
import Mathlib.Basic.Complex.BigOperators

/-! # Real and complex traces of finite-dimensional endomorphisms

These are the scalar-restriction identities required before connecting the
Kähler real curvature-trace formula with a complex Chern-Weil trace.
No geometric connection or characteristic-class identification is assumed.
-/

open Complex Module

namespace RicciFlow.Geometry.Kahler

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
  [IsScalarTower ℝ ℂ V]

/-- Restriction of a complex endomorphism has twice the real part of its complex trace. -/
theorem trace_restrictScalars [FiniteDimensional ℂ V] (A : V →ₗ[ℂ] V) :
    LinearMap.trace ℝ V (A.restrictScalars ℝ) =
      2 * (LinearMap.trace ℂ V A).re := by
  classical
  let b := Module.finBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℝ (Complex.basisOneI.smulTower b),
    LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply]
  simp only [LinearMap.toMatrix_apply, Basis.smulTower_repr,
    Basis.smulTower_apply, LinearMap.restrictScalars_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, Complex.coe_basisOneI,
    Complex.coe_basisOneI_repr, Complex.mul_re, Complex.mul_im, two_mul]


/-- The imaginary trace is detected by real tracing after multiplication by `I`. -/
theorem trace_I_restrictScalars [FiniteDimensional ℂ V] (A : V →ₗ[ℂ] V) :
    LinearMap.trace ℝ V ((Complex.I • A).restrictScalars ℝ) =
      -2 * (LinearMap.trace ℂ V A).im := by
  rw [trace_restrictScalars, map_smul]
  simp only [smul_eq_mul, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, zero_sub, mul_neg, neg_mul]

end RicciFlow.Geometry.Kahler
