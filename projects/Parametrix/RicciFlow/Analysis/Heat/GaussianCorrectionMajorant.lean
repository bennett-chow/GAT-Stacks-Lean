/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.GaussianSeries
import RicciFlow.Analysis.Heat.GaussianConvolution

/-!
# Uniform Gaussian correction majorants

The residual time power offsets the Gaussian normalization. The width is fixed
throughout the infinite sum, including arbitrarily small positive time gaps.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace HeatKernel

/-- The first residual time power controls the normalized Gaussian uniformly
over every spatial pair and every positive gap below the prescribed horizon. -/
theorem pow_mul_metricGaussian_le {X : Type*} [PseudoMetricSpace X]
    {α c h T : ℝ} {m : ℕ} (hc : 0 < c) (hh : 0 < h) (hT : h ≤ T)
    (hm : α ≤ m) (x y : X) :
    h ^ m * metricGaussian α c h x y ≤ T ^ ((m : ℝ) - α) := by
  have he : Real.exp (-dist x y ^ 2 / (c * h)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (mul_pos hc hh).le
  have hp : h ^ m * h ^ (-α) = h ^ ((m : ℝ) - α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hh]
    rfl
  calc
    h ^ m * metricGaussian α c h x y =
        h ^ ((m : ℝ) - α) * Real.exp (-dist x y ^ 2 / (c * h)) := by
      rw [metricGaussian, ← mul_assoc, hp]
    _ ≤ h ^ ((m : ℝ) - α) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hh.le _)
    _ ≤ T ^ ((m : ℝ) - α) := Real.rpow_le_rpow hh.le hT (sub_nonneg.mpr hm)

/-- A fixed-width Gaussian factorial estimate gives uniform convergence on
all positive gaps up to the horizon, without a compactness assumption on space. -/
theorem tendstoUniformlyOn_metricGaussianCorrection {X F : Type*}
    [PseudoMetricSpace X] [NormedAddCommGroup F] [CompleteSpace F]
    {A B α c T : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hα : 0 ≤ α) (hc : 0 < c)
    (m : ℕ) (hm : α ≤ m) (v : ℕ → ℝ × X × X → F)
    (hv : ∀ k p, 0 < p.1 → p.1 ≤ T →
      ‖v k p‖ ≤ gaussianCorrectionCoefficient A B α m p.1 k *
        metricGaussian α c p.1 p.2.1 p.2.2) :
    TendstoUniformlyOn (fun n p => ∑ k ∈ Finset.range n, v k p)
      (fun p => ∑' k, v k p) Filter.atTop {p | 0 < p.1 ∧ p.1 ≤ T} := by
  apply tendstoUniformlyOn_gaussianCorrection hA hB hα m
    (fun p : ℝ × X × X => p.1)
    (fun p => metricGaussian α c p.1 p.2.1 p.2.2) _
    (D := T ^ ((m : ℝ) - α))
  · exact fun _ hp => hp.1.le
  · exact fun _ hp => hp.2
  · exact fun p hp => (metricGaussian_pos α c hp.1 p.2.1 p.2.2).le
  · exact fun p hp => pow_mul_metricGaussian_le hc hp.1 hp.2 hm p.2.1 p.2.2
  · exact fun k p hp => hv k p hp.1 hp.2

end HeatKernel
