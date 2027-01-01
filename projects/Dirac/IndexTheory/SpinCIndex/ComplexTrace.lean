import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.AlgebraTower
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Real and complex traces of the same finite-dimensional operator

Realification of a complex-linear endomorphism doubles the real part of its
complex trace. This is the normalization needed when real bundle heat APIs
are used for a complex spinor kernel. It is a statement about the same map
under restriction of scalars, not about unrelated real and complex matrices.
-/

noncomputable section

open Module
open scoped BigOperators

namespace LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]

/-- The real trace of a complex-linear map is twice the real part of its
complex trace, with the original endomorphism retained by scalar restriction. -/
theorem trace_restrictScalars_real_complex (T : V →ₗ[ℂ] V) :
    trace ℝ V (T.restrictScalars ℝ) = 2 * (trace ℂ V T).re := by
  classical
  let b := Module.finBasis ℂ V
  rw [trace_eq_matrix_trace ℝ (Complex.basisOneI.smulTower b),
    trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_prod_type,
    Basis.smulTower_apply, LinearMap.restrictScalars_apply, map_smul,
    Basis.smulTower_repr, Finsupp.smul_apply, smul_eq_mul]
  simp [Fin.sum_univ_two, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Complex.mul_re, Complex.mul_im, two_mul]

end LinearMap

namespace LinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

/-- A Hermitian endomorphism has real complex trace. -/
theorem IsSymmetric.ofReal_re_trace {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric) :
    ((trace ℂ V T).re : ℂ) = trace ℂ V T := by
  rw [hT.trace_eq_sum_eigenvalues rfl]
  simp

/-- For a Hermitian map, the real trace is twice its complex trace, not the
complex trace itself. This is an equality in `ℂ` after the real trace is cast. -/
theorem IsSymmetric.ofReal_trace_restrictScalars {T : V →ₗ[ℂ] V}
    (hT : T.IsSymmetric) :
    (trace ℝ V (T.restrictScalars ℝ) : ℂ) = 2 * trace ℂ V T := by
  rw [trace_restrictScalars_real_complex]
  push_cast
  rw [hT.ofReal_re_trace]

/-- The same normalization applies to a Hermitian insertion commuting with
a Hermitian kernel endomorphism, as for a chirality-inserted diagonal kernel. -/
theorem ofReal_trace_restrictScalars_mul_of_commute
    {Γ K : V →ₗ[ℂ] V} (hΓ : Γ.IsSymmetric) (hK : K.IsSymmetric)
    (hcomm : Commute Γ K) :
    (trace ℝ V ((Γ * K).restrictScalars ℝ) : ℂ) = 2 * trace ℂ V (Γ * K) :=
  (hΓ.mul_of_commute hK hcomm).ofReal_trace_restrictScalars

end LinearMap
