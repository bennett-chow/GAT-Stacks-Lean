import Continuation.DiracGaussianResidual.Polynomial

/-! Diagonal values of the cutoff Gaussian and their positive-time continuity. -/
noncomputable section
open DifferentialGeometry.Analysis.HeatEquation
namespace IndexTheory.Analysis

theorem cutoff_gaussian_at_center {M : Type*} {F : M → Type*}
    [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℝ (F x)]
    (c : M) (η : ℝ) (φ : M → ℝ) (u : ℕ → ∀ x, F x) (w : ℕ → F c)
    (hη : η = 1) (hφ : φ c = 0) (hw : ∀ j, η • u j c = w j) (t : ℝ) :
    η • bundleGaussianPolynomial 4 φ u 6 t c = ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
      ∑ j ∈ Finset.range (6 + 1), t ^ j • w j := by
  subst η
  simp only [one_smul] at hw
  simp only [one_smul, bundleGaussianPolynomial, hφ, neg_zero, zero_div, Real.exp_zero,
    mul_one, hw]

theorem continuousAt_diagonal_gaussian_polynomial {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (w : ℕ → V) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s : ℝ => ((4 * Real.pi * s) ^ (-(4 : ℝ) / 2)) •
      ∑ j ∈ Finset.range (6 + 1), s ^ j • w j) t := by
  have h : ContinuousAt (fun s : ℝ => 4 * Real.pi * s) t :=
    continuousAt_const.mul continuousAt_id
  apply (h.rpow_const (Or.inl (show 4 * Real.pi * t ≠ 0 by positivity))).smul
  fun_prop

end IndexTheory.Analysis
