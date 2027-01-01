import Smoothability.LinearAlgebra.PositiveCliffordQuaternionic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Ordinary chirality-weighted traces of the original four-dimensional Clifford matrices. -/
noncomputable section
open scoped Matrix
namespace Smoothability.PositiveCliffordQuaternionic

/-- The original positive-minus-negative chirality has zero ordinary trace. -/
theorem trace_chirality : Matrix.trace chirality = 0 := by
  norm_num [Matrix.trace, chirality, Fin.sum_univ_succ]

/-- The original chirality-weighted trace of two original symbols vanishes. -/
theorem trace_chirality_symbol_mul (v w : Fin 4 → ℝ) :
    Matrix.trace (chirality * symbol v * symbol w) = 0 := by
  simp [Matrix.trace, chirality, symbol, Fin.sum_univ_succ]
  ring

/-- A single original Clifford symbol has zero chirality-weighted trace. -/
theorem trace_chirality_symbol (v : Fin 4 → ℝ) :
    Matrix.trace (chirality * symbol v) = 0 := by
  simp [Matrix.trace, chirality, symbol, Fin.sum_univ_succ]

/-- Three original Clifford symbols also have zero chirality-weighted trace. -/
theorem trace_chirality_three_symbols (u v w : Fin 4 → ℝ) :
    Matrix.trace (chirality * symbol u * symbol v * symbol w) = 0 := by
  simp [Matrix.trace, chirality, symbol, Fin.sum_univ_succ]

/-- The orientation sign is fixed by the original ordered four-symbol volume. -/
theorem trace_chirality_ordered_volume :
    Matrix.trace (chirality * (symbol (Pi.single 0 1) * symbol (Pi.single 1 1) *
      symbol (Pi.single 2 1) * symbol (Pi.single 3 1))) = -4 := by
  have hv : symbol (Pi.single 0 1) * symbol (Pi.single 1 1) *
      symbol (Pi.single 2 1) * symbol (Pi.single 3 1) = -chirality := by
    rw [chirality_eq_neg_volume, neg_neg]
  rw [hv, Matrix.mul_neg, chirality_sq]
  norm_num [Matrix.trace, Fin.sum_univ_succ]

/-- The four-symbol supertrace is minus four times the oriented determinant of the
original real vector coordinates. -/
theorem trace_chirality_four_symbols (v : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix.trace (chirality * symbol (v 0) * symbol (v 1) * symbol (v 2) * symbol (v 3)) =
      -4 * ((Matrix.det v : ℝ) : ℂ) := by
  rw [Matrix.det_succ_row_zero]
  simp [Matrix.trace, chirality, symbol, Fin.sum_univ_succ,
    Matrix.det_fin_three, Matrix.submatrix_apply]
  ring_nf
  norm_num [Fin.succAbove]
  ring

end Smoothability.PositiveCliffordQuaternionic
