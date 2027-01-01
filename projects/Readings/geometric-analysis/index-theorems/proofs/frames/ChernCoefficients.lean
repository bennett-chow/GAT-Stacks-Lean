import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Coefficients of the angular form with unnormalized alternation.
The coefficient at m also gives the Euler normalization. -/

noncomputable section
open MeasureTheory Metric Set Nat Real
open scoped Real
namespace IndexTheory.EvenRank

def coefficient (m k : ℕ) : ℝ :=
  1 / ((2 * π)^m * 2^k * (k.factorial : ℝ) * ((2 * (m-k) - 1).doubleFactorial : ℝ))

theorem coefficient_step {m k : ℕ} (hk : k < m) :
    coefficient m k * (2 * ((m-k-1 : ℕ) : ℝ) + 1) =
    coefficient m (k+1) * (2 * ((k : ℝ)+1)) := by
  have h : 2 * (m-k) - 1 = 2 * (m-k-1) + 1 := by omega
  have h' : m - (k+1) = m - k - 1 := by omega
  unfold coefficient
  rw [h, doubleFactorial_add_one, h', factorial_succ, pow_succ (2 : ℝ) k]
  push_cast
  field_simp

theorem coefficient_last (m : ℕ) :
    coefficient m m = 1 / ((2*π)^m * 2^m * (m.factorial : ℝ)) := by
  simp [coefficient, doubleFactorial]

/-- The fiber term integrates to one for Euclidean sphere measure in every even rank. -/
theorem fiber_normalization (m : ℕ) (hm : 0 < m) :
    (∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (2*m))) 1,
      coefficient m 0 * ((2*m - 1).factorial : ℝ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (2*m)))).toSphere) = 1 := by
  have hn : 0 < 2*m := by omega
  let : NeZero (2*m) := ⟨hn.ne'⟩
  rw [integral_const, Measure.toSphere_real_apply_univ, smul_eq_mul,
    measureReal_def, EuclideanSpace.volume_ball, finrank_euclideanSpace, Fintype.card_fin]
  have hg : Gamma (↑(2*m : ℕ) / 2 + 1) = (m.factorial : ℝ) := by
    rw [show (↑(2*m : ℕ) : ℝ) / 2 = m by push_cast; ring, Gamma_nat_eq_factorial]
  have hp : √π ^ (2*m) = π ^ m := by rw [pow_mul, sq_sqrt pi_pos.le]
  have hf : (2*m) * (2*m-1).factorial =
      (2^m * m.factorial) * (2*m-1).doubleFactorial := by
    have hu := factorial_eq_mul_doubleFactorial (2*m-1)
    rw [Nat.sub_add_cancel hn, doubleFactorial_two_mul] at hu
    rw [← hu]
    exact Nat.mul_factorial_pred hn.ne'
  have hr : (↑(2*m : ℕ) : ℝ) * ((2*m-1).factorial : ℝ) =
      (2^m * (m.factorial : ℝ)) * ((2*m-1).doubleFactorial : ℝ) := by exact_mod_cast hf
  rw [hg, hp, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  simp only [coefficient, pow_zero, factorial_zero, Nat.cast_one, Nat.sub_zero, mul_one, mul_pow]
  field_simp
  nlinarith only [hr]

end IndexTheory.EvenRank
