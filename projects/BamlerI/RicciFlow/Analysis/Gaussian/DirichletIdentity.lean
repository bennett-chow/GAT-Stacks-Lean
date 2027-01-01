/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.MehlerGenerator

/-! # Gaussian Dirichlet identity for the actual generator -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open scoped RealInnerProductSpace
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual generator satisfies the Gaussian Dirichlet identity.
No bound on h itself is required; its first and second differentials are bounded. -/
theorem integral_ornsteinUhlenbeck_mul {h k : E → ℝ} (hh : ContDiff ℝ 2 h)
    (hk : ContDiff ℝ 1 k) {C D H F : ℝ}
    (hC : ∀ x, ‖k x‖ ≤ C) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ H)
    (hF : ∀ x, ‖fderiv ℝ k x‖ ≤ F) :
    Integrable (fun x => ornsteinUhlenbeck h x * k x) (stdGaussian E) ∧
      (∫ x, ornsteinUhlenbeck h x * k x ∂stdGaussian E) =
        -∫ x, ∑ i, fderiv ℝ h x (stdOrthonormalBasis ℝ E i) *
          fderiv ℝ k x (stdOrthonormalBasis ℝ E i) ∂stdGaussian E := by
  let e := stdOrthonormalBasis ℝ E
  let f (i : Fin (Module.finrank ℝ E)) (x : E) := fderiv ℝ h x (e i)
  have hd1 : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (by norm_num)
  have hf (i) : ContDiff ℝ 1 (f i) := hd1.clm_apply contDiff_const
  have hfB (i) (x : E) : ‖f i x‖ ≤ D := by
    have := (fderiv ℝ h x).le_opNorm (e i)
    simpa only [e.norm_eq_one, mul_one] using this.trans (by
      simpa only [e.norm_eq_one, mul_one] using hD x)
  have hfd (i) (x : E) : fderiv ℝ (f i) x = (fderiv ℝ (fderiv ℝ h) x).flip (e i) := by
    dsimp only [f]
    rw [fderiv_clm_apply (hd1.differentiable (by simp) x) (differentiableAt_const _)]
    simp
  have hfD (i) (x : E) : ‖fderiv ℝ (f i) x‖ ≤ H := by
    rw [hfd]
    have := ((fderiv ℝ (fderiv ℝ h) x).flip).le_opNorm (e i)
    simpa only [e.norm_eq_one, mul_one, ContinuousLinearMap.opNorm_flip] using
      this.trans (by
        simpa only [e.norm_eq_one, mul_one, ContinuousLinearMap.opNorm_flip] using hH x)
  have hip (i) := (integrable_fderiv_apply (hf i) (hfD i) (e i)).mul_bdd
    hk.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have hprodB (i) (x : E) : ‖f i x * k x‖ ≤ D * C := by
    rw [norm_mul]
    exact mul_le_mul (hfB i x) (hC x) (norm_nonneg _) ((norm_nonneg _).trans (hfB i x))
  have hix (i) : Integrable (fun x => ⟪e i, x⟫ * (f i x * k x)) (stdGaussian E) :=
    integrable_inner_mul ((hf i).continuous.mul hk.continuous) (hprodB i) (e i)
  have hir (i) := (integrable_fderiv_apply hk hF (e i)).bdd_mul
    (hf i).continuous.aestronglyMeasurable (Eventually.of_forall (hfB i))
  have he (x : E) : ornsteinUhlenbeck h x * k x = ∑ i,
      (fderiv ℝ (f i) x (e i) * k x - ⟪e i, x⟫ * (f i x * k x)) := by
    have hx := congrArg (fderiv ℝ h x) (e.sum_repr x)
    have hx' : fderiv ℝ h x x = ∑ i, ⟪e i, x⟫ * f i x := by
      simpa only [map_sum, map_smul, smul_eq_mul, e.repr_apply_apply, f] using hx.symm
    rw [ornsteinUhlenbeck, hx']
    simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hfd, ContinuousLinearMap.flip_apply]
    simp only [sub_mul, Finset.sum_mul, Finset.sum_sub_distrib, mul_assoc, e]
  have his (i) : Integrable (fun x =>
      fderiv ℝ (f i) x (e i) * k x - ⟪e i, x⟫ * (f i x * k x)) (stdGaussian E) :=
    (hip i).sub (hix i)
  have hi : Integrable (fun x => ornsteinUhlenbeck h x * k x) (stdGaussian E) := by
    simp_rw [he]
    exact integrable_finsetSum _ (fun i _ => his i)
  refine ⟨hi, ?_⟩
  simp_rw [he]
  change (∫ x, ∑ i, (fderiv ℝ (f i) x (e i) * k x -
      ⟪e i, x⟫ * (f i x * k x)) ∂stdGaussian E) =
    -∫ x, ∑ i, f i x * fderiv ℝ k x (e i) ∂stdGaussian E
  rw [integral_finsetSum _ (fun i _ => his i),
    integral_finsetSum _ (fun i _ => hir i), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_sub (hip i) (hix i)]
  have hp := integral_fderiv_mul (hf i) hk (hfB i) hC (hfD i) hF (e i)
  change (∫ x, fderiv ℝ (f i) x (e i) * k x ∂stdGaussian E) -
    (∫ x, ⟪e i, x⟫ * (f i x * k x) ∂stdGaussian E) =
      -(∫ x, f i x * fderiv ℝ k x (e i) ∂stdGaussian E)
  linarith

end RicciFlow.Analysis.Gaussian
