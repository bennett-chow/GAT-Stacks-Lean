/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.MehlerSecondDerivative
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! # The actual Euclidean Laplacian of the Mehler average -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The pinned Euclidean Laplacian commutes with the explicit Mehler average,
with the exact exp(-2t) factor. -/
theorem laplacian_mehler {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    {B D H : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ H) (t : ℝ) (x : E) :
    Laplacian.laplacian (mehler h t) x =
      Real.exp (-2 * t) * mehler (Laplacian.laplacian h) t x := by
  let e := stdOrthonormalBasis ℝ E
  let z (y : E) := Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y
  have hc : Continuous (fderiv ℝ (fderiv ℝ h)) :=
    (hh.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by simp)
  have hi : Integrable (fun y : E => fderiv ℝ (fderiv ℝ h) (z y)) (stdGaussian E) :=
    integrable_mehler_integrand (h := fderiv ℝ (fderiv ℝ h)) hc hH t x
  have he (v : E) : mehler (fderiv ℝ (fderiv ℝ h)) t x v v =
      ∫ y, fderiv ℝ (fderiv ℝ h) (z y) v v ∂stdGaussian E := by
    let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)
    exact (L.integral_comp_comm hi).symm
  have hess (i) : Integrable
      (fun y => fderiv ℝ (fderiv ℝ h) (z y) (e i) (e i)) (stdGaussian E) := by
    have hc' : Continuous (fun y => fderiv ℝ (fderiv ℝ h) (z y) (e i) (e i)) :=
      ((hc.comp (by dsimp [z]; fun_prop)).clm_apply continuous_const).clm_apply continuous_const
    apply (integrable_const H).mono' hc'.aestronglyMeasurable
    exact Eventually.of_forall fun y => by
      have h1 := (fderiv ℝ (fderiv ℝ h) (z y)).le_opNorm (e i)
      have h2 := (fderiv ℝ (fderiv ℝ h) (z y) (e i)).le_opNorm (e i)
      simp only [e.norm_eq_one, mul_one] at h1 h2
      exact h2.trans (h1.trans (hH _))
  have hl (f : E → ℝ) (u : E) : Laplacian.laplacian f u =
      ∑ i, fderiv ℝ (fderiv ℝ f) u (e i) (e i) := by
    simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply, e]
  rw [hl, fderiv_fderiv_mehler hh hB hD hH]
  simp only [smul_apply, smul_eq_mul, he]
  change (∑ i, Real.exp (-2 * t) * ∫ y,
    fderiv ℝ (fderiv ℝ h) (z y) (e i) (e i) ∂stdGaussian E) =
      Real.exp (-2 * t) * ∫ y, Laplacian.laplacian h (z y) ∂stdGaussian E
  simp_rw [hl]
  rw [integral_finsetSum _ (fun i _ => hess i), Finset.mul_sum]

end RicciFlow.Analysis.Gaussian
