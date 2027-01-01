/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.BernsteinEnergy
import RicciFlow.Analysis.Calculus.GradientNormDerivative

/-! # Quantitative coordinate contraction bounds for cutoff energies -/
set_option autoImplicit false
noncomputable section
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- A coordinate bilinear contraction is bounded by entry bounds and actual
operator norms. No positivity or symmetry of the matrix is needed here. -/
theorem abs_coordinate_dual_contraction_le (e : OrthonormalBasis ι ℝ E)
    (A : Matrix ι ι ℝ) (L M : E →L[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ i j, |A i j| ≤ K) :
    |∑ i, ∑ j, A i j * L (e i) * M (e j)| ≤
      (Fintype.card ι : ℝ) ^ 2 * K * ‖L‖ * ‖M‖ := by
  have hL (i : ι) : |L (e i)| ≤ ‖L‖ := by
    simpa only [Real.norm_eq_abs, e.norm_eq_one, mul_one] using L.le_opNorm (e i)
  have hM (i : ι) : |M (e i)| ≤ ‖M‖ := by
    simpa only [Real.norm_eq_abs, e.norm_eq_one, mul_one] using M.le_opNorm (e i)
  calc
    _ ≤ ∑ i, |∑ j, A i j * L (e i) * M (e j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j * L (e i) * M (e j)| :=
      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : ι, ∑ _j : ι, K * ‖L‖ * ‖M‖ := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hA i j) (hL i) (abs_nonneg _) hK)
        (hM j) (abs_nonneg _) (mul_nonneg hK (norm_nonneg _))
    _ = _ := by simp; ring

/-- A Hessian contraction is bounded by the actual bilinear operator norm. -/
theorem abs_coordinate_hessian_contraction_le (e : OrthonormalBasis ι ℝ E)
    (A : Matrix ι ι ℝ) (H : E →L[ℝ] E →L[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ i j, |A i j| ≤ K) :
    |∑ i, ∑ j, A i j * H (e i) (e j)| ≤
      (Fintype.card ι : ℝ) ^ 2 * K * ‖H‖ := by
  have hH (i j : ι) : |H (e i) (e j)| ≤ ‖H‖ := by
    have h₁ := (H (e i)).le_opNorm (e j)
    have h₂ := H.le_opNorm (e i)
    simp only [e.norm_eq_one, mul_one, Real.norm_eq_abs] at h₁ h₂
    exact h₁.trans h₂
  calc
    _ ≤ ∑ i, |∑ j, A i j * H (e i) (e j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j * H (e i) (e j)| :=
      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : ι, ∑ _j : ι, K * ‖H‖ := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul (hA i j) (hH i j) (abs_nonneg _) hK
    _ = _ := by simp; ring

/-- Young absorption from a squared derivative bound, without division by
any energy or cutoff value. -/
theorem cutoff_cross_young {ell P q g w z : ℝ}
    (hell : 0 < ell) (hP : 0 ≤ P) (hq : 0 ≤ q)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hgrad : g ^ 2 ≤ 4 * w * z) :
    P * q * g ≤ ell / 2 * q ^ 2 * z + (2 * P ^ 2 / ell) * w := by
  have hgs : g ≤ 2 * Real.sqrt w * Real.sqrt z := by
    have hs := Real.sq_sqrt hw
    have ht := Real.sq_sqrt hz
    have hp : 0 ≤ 2 * Real.sqrt w * Real.sqrt z := by positivity
    nlinarith [sq_nonneg (g - 2 * Real.sqrt w * Real.sqrt z)]
  have hm := mul_le_mul_of_nonneg_left hgs (mul_nonneg hP hq)
  have hy : 0 ≤ ell ^ 2 * q ^ 2 * z -
      4 * ell * P * q * Real.sqrt w * Real.sqrt z + 4 * P ^ 2 * w := by
    calc
      _ = (ell * q * Real.sqrt z - 2 * P * Real.sqrt w) ^ 2 := by
        ring_nf
        rw [Real.sq_sqrt hw, Real.sq_sqrt hz]
      _ ≥ 0 := sq_nonneg _
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * ell by positivity)
  apply (mul_le_mul_iff_right₀ hell).mp
  field_simp
  nlinarith only [hy, hm']

end RicciFlow.Analysis.Parabolic.LocalCylinder
