/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.ProductIntegrationByParts
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Integration by parts for the canonical finite-dimensional Gaussian -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The canonical Gaussian integration-by-parts identity in an orthonormal
basis direction, for a bounded C1 input with bounded actual differential. -/
theorem integral_fderiv_orthonormalBasis {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    {h : E → ℝ} (hh : ContDiff ℝ 1 h) {B D : ℝ}
    (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D) (i : Fin n) :
    ∫ x, fderiv ℝ h x (b i) ∂stdGaussian E =
      ∫ x, ⟪b i, x⟫ * h x ∂stdGaussian E := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let T : (Fin (n + 1) → ℝ) → E := fun x => ∑ j, x j • b j
    have hT : Continuous T := by dsimp [T]; fun_prop
    have hdf : Continuous (fun x => fderiv ℝ h x (b i)) :=
      (hh.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdfB (x : E) : ‖fderiv ℝ h x (b i)‖ ≤ D := by
      have := (fderiv ℝ h x).le_opNorm (b i)
      simpa only [b.norm_eq_one, mul_one] using this.trans (by
        simpa only [b.norm_eq_one, mul_one] using hD x)
    have hTi (x : Fin (n + 1) → ℝ) : ⟪b i, T x⟫ = x i := by
      simp [T, inner_sum, inner_smul_right, b.inner_eq_ite]
    have hprod : Continuous (fun x : E => ⟪b i, x⟫ * h x) := by fun_prop
    rw [stdGaussian_eq_map_pi_orthonormalBasis b,
      integral_map hT.measurable.aemeasurable hdf.aestronglyMeasurable,
      integral_map hT.measurable.aemeasurable hprod.aestronglyMeasurable]
    change (∫ x, fderiv ℝ h (T x) (b i) ∂Measure.pi (fun _ : Fin (n+1) => gaussianReal 0 1)) =
      ∫ x, ⟪b i, T x⟫ * h (T x) ∂Measure.pi (fun _ : Fin (n+1) => gaussianReal 0 1)
    simp_rw [hTi]
    apply integral_deriv_pi_gaussian i
    · intro y x
      have he (t : ℝ) : T (i.insertNth t y) =
          t • b i + ∑ j : Fin n, y j • b (i.succAbove j) := by
        dsimp only [T]
        rw [Fin.sum_univ_succAbove _ i]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      have hd : HasDerivAt (fun t => T (i.insertNth t y)) (b i) x := by
        simp_rw [he]
        simpa only [one_smul, id_eq] using ((hasDerivAt_id x).smul_const (b i)).add_const
          (∑ j : Fin n, y j • b (i.succAbove j))
      exact ((hh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x hd)
    · exact (integrable_const B).mono' (hh.continuous.comp hT).aestronglyMeasurable
        (Eventually.of_forall fun x => hB (T x))
    · exact (integrable_const D).mono' (hdf.comp hT).aestronglyMeasurable
        (Eventually.of_forall fun x => hdfB (T x))
    · exact (integrable_eval (i := i) IsGaussian.integrable_id).mul_bdd
        (hh.continuous.comp hT).aestronglyMeasurable (Eventually.of_forall fun x => hB (T x))


/-- Bounded actual differential gives integrability of every directional derivative. -/
theorem integrable_fderiv_apply {h : E → ℝ} (hh : ContDiff ℝ 1 h) {D : ℝ}
    (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D) (v : E) :
    Integrable (fun x => fderiv ℝ h x v) (stdGaussian E) := by
  apply (integrable_const (D * ‖v‖)).mono'
    ((hh.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  exact Eventually.of_forall fun x => ((fderiv ℝ h x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg v))

/-- A bounded continuous scalar times any linear coordinate is Gaussian-integrable. -/
theorem integrable_inner_mul {h : E → ℝ} (hh : Continuous h) {B : ℝ}
    (hB : ∀ x, ‖h x‖ ≤ B) (v : E) :
    Integrable (fun x => ⟪v, x⟫ * h x) (stdGaussian E) :=
  (IsGaussian.integrable_id.const_inner v).mul_bdd hh.aestronglyMeasurable
    (Eventually.of_forall hB)

/-- Integration by parts in any actual vector direction of the canonical
finite-dimensional standard Gaussian, including the zero-dimensional case. -/
theorem integral_fderiv {h : E → ℝ} (hh : ContDiff ℝ 1 h) {B D : ℝ}
    (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D) (v : E) :
    ∫ x, fderiv ℝ h x v ∂stdGaussian E =
      ∫ x, ⟪v, x⟫ * h x ∂stdGaussian E := by
  let b := stdOrthonormalBasis ℝ E
  have hv := b.sum_repr v
  conv_lhs => rw [← hv]
  conv_rhs => rw [← hv]
  simp_rw [map_sum, map_smul, sum_inner, real_inner_smul_left, Finset.sum_mul,
    smul_eq_mul]
  rw [integral_finsetSum, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul]
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_fderiv_orthonormalBasis b hh hB hD i]
  · intro i _
    simpa only [mul_assoc] using
      (integrable_inner_mul hh.continuous hB (b i)).const_mul ((b.repr v).ofLp i)
  · intro i _
    exact (integrable_fderiv_apply hh hD (b i)).const_mul _


/-- Weighted integration by parts for two bounded C1 functions with bounded
actual differentials. Both sides use the canonical standard Gaussian. -/
theorem integral_fderiv_mul {h k : E → ℝ} (hh : ContDiff ℝ 1 h)
    (hk : ContDiff ℝ 1 k) {B C D F : ℝ}
    (hB : ∀ x, ‖h x‖ ≤ B) (hC : ∀ x, ‖k x‖ ≤ C)
    (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D) (hF : ∀ x, ‖fderiv ℝ k x‖ ≤ F) (v : E) :
    (∫ x, fderiv ℝ h x v * k x ∂stdGaussian E) =
      (∫ x, ⟪v, x⟫ * (h x * k x) ∂stdGaussian E) -
        ∫ x, h x * fderiv ℝ k x v ∂stdGaussian E := by
  have hC0 := (norm_nonneg (k 0)).trans (hC 0)
  have hprod (x : E) : ‖h x * k x‖ ≤ B * C := by
    rw [norm_mul]
    exact mul_le_mul (hB x) (hC x) (norm_nonneg _) ((norm_nonneg _).trans (hB x))
  have hdprod (x : E) : ‖fderiv ℝ (h * k) x‖ ≤ B * F + C * D := by
    rw [fderiv_mul (hh.differentiable (by simp) x) (hk.differentiable (by simp) x)]
    apply (norm_add_le _ _).trans
    simp only [norm_smul]
    exact add_le_add (mul_le_mul (hB x) (hF x) (norm_nonneg _)
      ((norm_nonneg _).trans (hB x)))
      (mul_le_mul (hC x) (hD x) (norm_nonneg _) hC0)
  have hibp := integral_fderiv (hh.mul hk) hprod hdprod v
  have hi1 := (integrable_fderiv_apply hh hD v).mul_bdd
    hk.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have hi2 := (integrable_fderiv_apply hk hF v).bdd_mul
    hh.continuous.aestronglyMeasurable (Eventually.of_forall hB)
  simp_rw [fderiv_fun_mul (hh.differentiable (by simp) _) (hk.differentiable (by simp) _),
    add_apply, smul_apply, smul_eq_mul] at hibp
  rw [integral_add hi2 (by simpa only [mul_comm] using hi1)] at hibp
  apply eq_sub_iff_add_eq.mpr
  simpa only [Pi.mul_apply, mul_comm, add_comm] using hibp

end RicciFlow.Analysis.Gaussian

