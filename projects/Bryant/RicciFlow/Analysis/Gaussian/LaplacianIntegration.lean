/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! # Gaussian integration of the actual Euclidean Laplacian -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open scoped RealInnerProductSpace
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem laplacian_hessian (h : E → ℝ) (x : E) :
    Laplacian.laplacian h x = ∑ i, fderiv ℝ (fderiv ℝ h) x
      (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) := by
  simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply]

/-- The actual Laplacian of a C2 function with bounded Hessian is integrable
after every scalar affine change of Gaussian variables. -/
theorem integrable_laplacian_affine {h : E → ℝ} (hh : ContDiff ℝ 2 h) {H : ℝ}
    (hH : ∀ z, ‖fderiv ℝ (fderiv ℝ h) z‖ ≤ H) (x : E) (b : ℝ) :
    Integrable (fun y => Laplacian.laplacian h (x + b • y)) (stdGaussian E) := by
  simp_rw [laplacian_hessian]
  apply integrable_finsetSum
  intro i _
  let v := stdOrthonormalBasis ℝ E i
  have hv : ‖v‖ = 1 := (stdOrthonormalBasis ℝ E).norm_eq_one i
  have hc : Continuous (fun y => fderiv ℝ (fderiv ℝ h) (x + b • y) v v) :=
    ((((hh.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by simp)).comp
      (by fun_prop)).clm_apply continuous_const).clm_apply continuous_const
  apply (integrable_const H).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun y => by
    have h1 := (fderiv ℝ (fderiv ℝ h) (x + b • y)).le_opNorm v
    have h2 := (fderiv ℝ (fderiv ℝ h) (x + b • y) v).le_opNorm v
    simp only [hv, mul_one] at h1 h2
    exact h2.trans (h1.trans (hH _))

/-- Gaussian integration by parts turns the actual affine directional
first differential into the actual Euclidean Laplacian. -/
theorem integral_fderiv_affine_apply_self {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    {D H : ℝ} (hD : ∀ z, ‖fderiv ℝ h z‖ ≤ D)
    (hH : ∀ z, ‖fderiv ℝ (fderiv ℝ h) z‖ ≤ H) (x : E) (b : ℝ) :
    (∫ y, fderiv ℝ h (x + b • y) y ∂stdGaussian E) =
      b * ∫ y, Laplacian.laplacian h (x + b • y) ∂stdGaussian E := by
  let e := stdOrthonormalBasis ℝ E
  have hd1 : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (by norm_num)
  have hH0 : 0 ≤ H := (norm_nonneg (fderiv ℝ (fderiv ℝ h) 0)).trans (hH 0)
  let f (i : Fin (Module.finrank ℝ E)) (y : E) := fderiv ℝ h (x + b • y) (e i)
  have hf (i) : ContDiff ℝ 1 (f i) :=
    (hd1.comp (contDiff_const.add (contDiff_const.smul contDiff_id))).clm_apply contDiff_const
  have hfB (i) (y : E) : ‖f i y‖ ≤ D := by
    exact ((fderiv ℝ h (x + b • y)).le_opNorm (e i)).trans (by
      simpa only [e.norm_eq_one, mul_one] using hD (x + b • y))
  have hfd (i) (y v : E) : fderiv ℝ (f i) y v =
      b * fderiv ℝ (fderiv ℝ h) (x + b • y) v (e i) := by
    have ha := HasFDerivAt.const_add x ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul b)
    have hc := (hd1.differentiable (by simp) (x + b • y)).hasFDerivAt.comp y ha
    have he := (hc.clm_apply (hasFDerivAt_const (e i) y)).fderiv
    change fderiv ℝ (fun z => fderiv ℝ h (x + b • z) (e i)) y v = _
    simp only [Function.comp_def, Pi.smul_apply, id_eq] at he
    rw [he]
    simp [smul_apply]
  have hfD (i) (y : E) : ‖fderiv ℝ (f i) y‖ ≤ |b| * H := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg _) hH0)
    intro v
    rw [hfd, norm_mul, Real.norm_eq_abs b]
    have h1 := (fderiv ℝ (fderiv ℝ h) (x + b • y)).le_opNorm v
    have h2 := (fderiv ℝ (fderiv ℝ h) (x + b • y) v).le_opNorm (e i)
    simp only [e.norm_eq_one, mul_one] at h2
    calc
      |b| * ‖fderiv ℝ (fderiv ℝ h) (x + b • y) v (e i)‖
        ≤ |b| * (H * ‖v‖) := mul_le_mul_of_nonneg_left
          (h2.trans (h1.trans (mul_le_mul_of_nonneg_right (hH _) (norm_nonneg _))))
          (abs_nonneg _)
      _ = _ := by ring
  have hi (i) := integrable_inner_mul (hf i).continuous (hfB i) (e i)
  have heq (y : E) : fderiv ℝ h (x + b • y) y = ∑ i, ⟪e i, y⟫ * f i y := by
    have he := congrArg (fderiv ℝ h (x + b • y)) (e.sum_repr y)
    simpa only [map_sum, map_smul, smul_eq_mul, e.repr_apply_apply, f] using he.symm
  simp_rw [heq, laplacian_hessian]
  rw [integral_finsetSum _ (fun i _ => hi i), integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_fderiv (hf i) (hfB i) (hfD i) (e i)]
    simp_rw [hfd]
    rw [integral_const_mul]
  · intro i _
    have hc : Continuous (fun y => fderiv ℝ (fderiv ℝ h) (x + b • y) (e i) (e i)) :=
      (((hd1.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply
        continuous_const).clm_apply continuous_const
    apply (integrable_const H).mono' hc.aestronglyMeasurable
    exact Eventually.of_forall fun y => by
      have h1 := (fderiv ℝ (fderiv ℝ h) (x + b • y)).le_opNorm (e i)
      have h2 := (fderiv ℝ (fderiv ℝ h) (x + b • y) (e i)).le_opNorm (e i)
      simp only [e.norm_eq_one, mul_one] at h1 h2
      exact h2.trans (h1.trans (hH _))

end RicciFlow.Analysis.Gaussian
