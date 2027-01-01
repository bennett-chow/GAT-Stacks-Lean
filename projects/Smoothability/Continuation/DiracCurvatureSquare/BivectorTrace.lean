import Continuation.DiracSupertraceAlgebra.MatrixTrace

/-! Original chirality traces of products of quarter-normalized bivector matrices. -/
noncomputable section
open scoped Matrix
namespace Smoothability.PositiveCliffordQuaternionic
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℂ
local notation "γ" => fun i : Fin 4 => symbol (Pi.single i 1)

private theorem trace_four_basis (i j k l : Fin 4) :
    Matrix.trace (chirality * (γ i * γ j) * (γ k * γ l)) =
      -4 * ((Matrix.det
        ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single l 1] : ℝ) : ℂ) := by
  have h :=
    trace_chirality_four_symbols ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single l 1]
  change Matrix.trace (chirality * γ i * γ j * γ k * γ l) = _ at h
  simpa only [mul_assoc] using h

/-- The original graded trace of two quarter-normalized bivector matrices is the
oriented determinant contraction, with its exact negative one-quarter factor.
The coefficients may be arbitrary complex matrices; no skewness is needed. -/
theorem trace_chirality_bivector_mul (A B : Mat) :
    Matrix.trace (chirality *
      ((1 / 4 : ℂ) • (∑ i : Fin 4, ∑ j : Fin 4, A i j • (γ i * γ j))) *
      ((1 / 4 : ℂ) • (∑ k : Fin 4, ∑ l : Fin 4, B k l • (γ k * γ l)))) =
      (-1 / 4 : ℂ) * ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        A i j * B k l *
          ((Matrix.det ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single l 1] : ℝ) : ℂ) := by
  simp only [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
    Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (1 / 4 : ℂ) * (B k l * ((1 / 4 : ℂ) *
    (A i j * Matrix.trace (chirality * (γ i * γ j) * (γ k * γ l))))) = _
  rw [trace_four_basis]
  ring

end Smoothability.PositiveCliffordQuaternionic
