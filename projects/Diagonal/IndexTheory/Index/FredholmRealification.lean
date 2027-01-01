import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import Mathlib.Tactic.Ring

/-!
# The realification of an actual complex Fredholm operator

The Seiberg–Witten dimension calculation uses the underlying real operator.
These comparisons use its actual kernel and quotient cokernel, rather than
assigning separate real spaces with asserted dimensions. The complex index is
`LinearMap.index`, independent of any characteristic-number formula.
-/

noncomputable section
namespace IndexTheory.Index

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The actual real kernel is the underlying real vector space of the actual
complex kernel. -/
def realificationKernelEquiv (D : E →L[ℂ] F) :
    (D.restrictScalars ℝ).ker ≃ₗ[ℝ] D.ker :=
  (D.ker.restrictScalarsEquiv ℝ).restrictScalars ℝ

/-- Restricting scalars preserves the actual quotient cokernel, including the
quotient relation rather than merely its dimension. -/
def realificationCokerEquiv (D : E →L[ℂ] F) :
    (F ⧸ (D.restrictScalars ℝ).range) ≃ₗ[ℝ] (F ⧸ D.range) :=
  Submodule.Quotient.restrictScalarsEquiv ℝ D.range

/-- The underlying real operator of a complex Fredholm map is Fredholm. No
finite-dimensional assumption on the ambient Banach spaces is introduced. -/
theorem isFredholm_realification (D : E →L[ℂ] F)
    (hD : ContinuousLinearMap.IsFredholm D) :
    ContinuousLinearMap.IsFredholm (D.restrictScalars ℝ) := by
  let : FiniteDimensional ℂ D.ker := hD.finite_ker
  let : FiniteDimensional ℂ (F ⧸ D.range) := hD.finite_coker
  let : FiniteDimensional ℝ D.ker := FiniteDimensional.trans ℝ ℂ D.ker
  let : FiniteDimensional ℝ (F ⧸ D.range) := FiniteDimensional.trans ℝ ℂ (F ⧸ D.range)
  refine ⟨hD.isStrictMap, hD.isClosed_range,
    (realificationKernelEquiv D).symm.finiteDimensional,
    (realificationCokerEquiv D).symm.finiteDimensional, ?_⟩
  obtain ⟨p, hp⟩ := hD.closedComplemented_ker
  exact ⟨p.restrictScalars ℝ, hp⟩

/-- Restricting scalars doubles the algebraic index of the SAME operator.
Interpret this as a Fredholm index only after Fredholmness has been proved;
`isFredholm_realification` supplies the real Fredholm assertion from the complex one. -/
theorem index_realification (D : E →L[ℂ] F) :
    (D.restrictScalars ℝ).toLinearMap.index = 2 * D.toLinearMap.index := by
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    (realificationKernelEquiv D).finrank_eq, (realificationCokerEquiv D).finrank_eq,
    finrank_real_of_complex, finrank_real_of_complex]
  push_cast
  ring

end IndexTheory.Index
