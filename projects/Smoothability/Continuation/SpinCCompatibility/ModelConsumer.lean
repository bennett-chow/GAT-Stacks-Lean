import Continuation.SpinCCompatibility.CoefficientCompatibility
import Continuation.SpinCCompatibility.SmoothCocycle

/-! # Nonzero geometric lift and native Clifford consumers -/

open scoped Matrix Matrix.Norms.Operator
open IndexTheory.Index Smoothability.SpinSpinCCompatibility
noncomputable section
namespace Smoothability.SpinSpinCConsumer

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A nonzero genuine skew coefficient, rather than a zero-connection test. -/
def rotation01 : LieAlgebra.Orthogonal.so (Fin 4) ℝ :=
  ⟨TwoFormRepresentation4.skewMatrix (Pi.single 0 1),
    (LieAlgebra.Orthogonal.mem_so (Fin 4) ℝ _).mpr
      (TwoFormRepresentation4.skewMatrix_transpose _)⟩

/-- The accepted geometric lift has the expected nonzero half-angle coefficient. -/
theorem rotation01_half_angle : infinitesimalMatrix rotation01 0 0 = Complex.I / 2 := by
  rw [infinitesimalMatrix_eq_spinLift]
  norm_num [rotation01, Spin4.spinLift, Spin4.twoFormClifford_eq,
    TwoFormRepresentation4.skewMatrix, TwoFormRepresentation4.pairFirst,
    TwoFormRepresentation4.pairSecond, Spin4.clifford, Pi.single_apply]
  ring

/-- The original negative Clifford action retains its metric square after actual transport. -/
theorem native_square (v : Fin 4 → ℝ) (ψ : Fin 4 → ℂ) :
    modelEquiv (((-Complex.I) • PositiveCliffordQuaternionic.symbol v) *ᵥ
      (((-Complex.I) • PositiveCliffordQuaternionic.symbol v) *ᵥ ψ)) =
      (-‖WithLp.toLp 2 v‖ ^ 2) • modelEquiv ψ := by
  rw [← model_clifford, ← model_clifford, Spin4.fiberSymbol_sq]

end Smoothability.SpinSpinCConsumer

