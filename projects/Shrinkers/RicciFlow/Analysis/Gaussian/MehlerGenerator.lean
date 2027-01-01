/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.MehlerTimeDerivative
import RicciFlow.Analysis.Gaussian.MehlerLaplacian
import RicciFlow.Analysis.Gaussian.LaplacianIntegration

/-! # The actual Ornstein--Uhlenbeck evolution equation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Ornstein--Uhlenbeck operator using the actual Euclidean Laplacian
and actual Frechet differential. -/
def ornsteinUhlenbeck (h : E → ℝ) (x : E) : ℝ :=
  Laplacian.laplacian h x - fderiv ℝ h x x

/-- The explicit Mehler average solves its actual generator equation at every
positive time, with no assumed PDE or abstract semigroup identity. -/
theorem hasDerivAt_mehler_generator {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    {B D H : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ H) {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s => mehler h s x) (ornsteinUhlenbeck (mehler h t) x) t := by
  let a := Real.exp (-t)
  let b := Real.sqrt (1 - Real.exp (-2 * t))
  let c := Real.exp (-2 * t) / b
  let z (y : E) := a • x + b • y
  have h1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hdf : Continuous (fderiv ℝ h) := h1.continuous_fderiv (by simp)
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hb : 0 < b := by
    apply Real.sqrt_pos.mpr
    have := Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)
    linarith
  have hcb : c * b = Real.exp (-2 * t) := div_mul_cancel₀ _ hb.ne'
  have hiD : Integrable (fun y => fderiv ℝ h (z y)) (stdGaussian E) :=
    integrable_mehler_integrand (h := fderiv ℝ h) hdf hD t x
  have hiX : Integrable (fun y => fderiv ℝ h (z y) x) (stdGaussian E) := by
    apply (integrable_const (D * ‖x‖)).mono'
      ((hdf.comp hz).clm_apply continuous_const).aestronglyMeasurable
    exact Eventually.of_forall fun y => ((fderiv ℝ h (z y)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _))
  have hiY : Integrable (fun y => fderiv ℝ h (z y) y) (stdGaussian E) := by
    apply (IsGaussian.integrable_id.norm.const_mul D).mono'
      ((hdf.comp hz).clm_apply continuous_id).aestronglyMeasurable
    exact Eventually.of_forall fun y => ((fderiv ℝ h (z y)).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _))
  have heX : (∫ y, fderiv ℝ h (z y) x ∂stdGaussian E) =
      mehler (fderiv ℝ h) t x x :=
    (ContinuousLinearMap.apply ℝ ℝ x).integral_comp_comm hiD
  have heY : (∫ y, fderiv ℝ h (z y) y ∂stdGaussian E) =
      b * mehler (Laplacian.laplacian h) t x :=
    integral_fderiv_affine_apply_self hh hD hH (a • x) b
  have he : (∫ y, fderiv ℝ h (z y) (-a • x + c • y) ∂stdGaussian E) =
      ornsteinUhlenbeck (mehler h t) x := by
    simp_rw [map_add, map_smul, smul_eq_mul]
    rw [integral_add (hiX.const_mul (-a)) (hiY.const_mul c),
      integral_const_mul, integral_const_mul, heX, heY]
    rw [ornsteinUhlenbeck, laplacian_mehler hh hB hD hH,
      fderiv_mehler h1 hB hD]
    simp only [smul_apply, smul_eq_mul]
    rw [← mul_assoc c, hcb]
    dsimp only [a]
    ring
  exact he ▸ (hasDerivAt_mehler_time h1 hB hD ht x).2


omit [MeasurableSpace E] [BorelSpace E] in
/-- The actual generator is continuous for a C2 input. -/
theorem continuous_ornsteinUhlenbeck {h : E → ℝ} (hh : ContDiff ℝ 2 h) :
    Continuous (ornsteinUhlenbeck h) := by
  have hd := (hh.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by simp)
  have hl : Continuous (Laplacian.laplacian h) := by
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact continuous_finsetSum _ (fun _ _ =>
      (hd.clm_apply continuous_const).clm_apply continuous_const)
  exact hl.sub ((hh.continuous_fderiv (by norm_num)).clm_apply continuous_id)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Bounded first and second differentials give a linear growth bound on
the actual generator, suitable for Gaussian first-moment domination. -/
theorem norm_ornsteinUhlenbeck_le {h : E → ℝ} {D H : ℝ}
    (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D) (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ H)
    (x : E) : ‖ornsteinUhlenbeck h x‖ ≤ (Module.finrank ℝ E : ℝ) * H + D * ‖x‖ := by
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    apply (norm_sum_le _ _).trans
    calc
      (∑ i, ‖iteratedFDeriv ℝ 2 h x ![stdOrthonormalBasis ℝ E i,
          stdOrthonormalBasis ℝ E i]‖) ≤ ∑ _ : Fin (Module.finrank ℝ E), H := by
        apply Finset.sum_le_sum
        intro i _
        simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 := (fderiv ℝ (fderiv ℝ h) x).le_opNorm (stdOrthonormalBasis ℝ E i)
        have h2 := (fderiv ℝ (fderiv ℝ h) x (stdOrthonormalBasis ℝ E i)).le_opNorm
          (stdOrthonormalBasis ℝ E i)
        simp only [(stdOrthonormalBasis ℝ E).norm_eq_one, mul_one] at h1 h2
        exact h2.trans (h1.trans (hH x))
      _ = _ := by simp
  · exact ((fderiv ℝ h x).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _))

end RicciFlow.Analysis.Gaussian

