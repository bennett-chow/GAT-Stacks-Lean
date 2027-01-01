import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Smoothability.Analysis.LpTwoNormIntegral
import Mathlib.Algebra.Order.Chebyshev

/-! # The actual standard partials control the full derivative energy -/
noncomputable section
open MeasureTheory
namespace Smoothability.SpinSpinCCompatibility
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- A direction derivative is bounded by the direction's Euclidean norm
times the sum of the norms of the actual standard partial derivatives. -/
theorem norm_apply_le_norm_mul_sum_coordinate
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (v : EuclideanSpace ℝ (Fin n)) :
    ‖L v‖ ≤ ‖v‖ * ∑ k : Fin n, ‖L (EuclideanSpace.single k 1)‖ := by
  have hv : v = ∑ k : Fin n, v k • EuclideanSpace.single k 1 := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
  have hL : L v = ∑ k : Fin n, v k • L (EuclideanSpace.single k 1) := by
    calc
      L v = L (∑ k : Fin n, v k • EuclideanSpace.single k 1) := congrArg L hv
      _ = _ := by simp only [map_sum, map_smul]
  calc
    ‖L v‖ = ‖∑ k : Fin n, v k • L (EuclideanSpace.single k 1)‖ := congrArg norm hL
    _ ≤ ∑ k : Fin n, ‖v k • L (EuclideanSpace.single k 1)‖ := norm_sum_le _ _
    _ = ∑ k : Fin n, ‖v k‖ * ‖L (EuclideanSpace.single k 1)‖ := by
      simp only [norm_smul]
    _ ≤ ∑ k : Fin n, ‖v‖ * ‖L (EuclideanSpace.single k 1)‖ := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v k) (norm_nonneg _)
    _ = ‖v‖ * ∑ k : Fin n, ‖L (EuclideanSpace.single k 1)‖ :=
      (Finset.mul_sum _ _ _).symm


/-- The Euclidean basis controls the full operator norm. -/
theorem opNorm_le_sum_coordinate (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F) :
    ‖L‖ ≤ ∑ k : Fin n, ‖L (EuclideanSpace.single k 1)‖ := by
  apply L.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro v
  simpa only [mul_comm] using norm_apply_le_norm_mul_sum_coordinate L v

/-- The integrated full derivative is bounded by the genuine standard partial L2 energies. -/
theorem integral_derivative_energy_le (f : EuclideanSpace ℝ (Fin n) → F)
    (hfd : MemLp (fderiv ℝ f) 2 volume)
    (hpartial : ∀ k : Fin n,
      MemLp (fun y => fderiv ℝ f y (EuclideanSpace.single k 1)) 2 volume) :
    (∫ y, ‖fderiv ℝ f y‖ ^ 2) ≤
      (n : ℝ) * ∑ k : Fin n,
        ‖(hpartial k).toLp (fun y => fderiv ℝ f y (EuclideanSpace.single k 1))‖ ^ 2 := by
  have hi (k : Fin n) : Integrable
      (fun y => ‖fderiv ℝ f y (EuclideanSpace.single k 1)‖ ^ 2) :=
    (hpartial k).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have he : (∫ y, (n : ℝ) * ∑ k : Fin n,
      ‖fderiv ℝ f y (EuclideanSpace.single k 1)‖ ^ 2) =
      (n : ℝ) * ∑ k : Fin n,
        ‖(hpartial k).toLp (fun y => fderiv ℝ f y (EuclideanSpace.single k 1))‖ ^ 2 := by
    rw [integral_const_mul, integral_finsetSum _ (fun k _ => hi k)]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    exact (hpartial k).norm_toLp_sq_integral.symm
  rw [← he]
  apply integral_mono (hfd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    ((integrable_finsetSum _ (fun k _ => hi k)).const_mul _)
  intro y
  have hs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun k : Fin n => ‖fderiv ℝ f y (EuclideanSpace.single k 1)‖)
  have hnorm := opNorm_le_sum_coordinate (fderiv ℝ f y)
  have hsum : 0 ≤ ∑ k : Fin n, ‖fderiv ℝ f y (EuclideanSpace.single k 1)‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  exact ((sq_le_sq₀ (norm_nonneg _) hsum).mpr hnorm).trans (by simpa using hs)

end Smoothability.SpinSpinCCompatibility
