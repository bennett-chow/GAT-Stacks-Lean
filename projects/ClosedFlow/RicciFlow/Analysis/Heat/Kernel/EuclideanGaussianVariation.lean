/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Kernel.EuclideanGaussian
import RicciFlow.Probability.Gaussian.TotalVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Native one-dimensional Euclidean heat-kernel sharpness

The pinned explicit Euclidean heat kernel at every positive gap is identified
with variance twice that gap. Its translated probability measures attain the
Gaussian TV profile, and no smaller linear coefficient works for all shifts.
This is a one-dimensional sharpness witness, outside the compact-flow setting.
It is not a construction of an evolving heat kernel on a manifold.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory
/-- The pinned one-dimensional Euclidean heat density has variance twice its positive gap. -/
theorem euclidean_heatKernel_eq_gaussianPDFReal {τ : ℝ} (hτ : 0 < τ) (m z : ℝ) :
    DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel τ (z-m) =
      gaussianPDFReal m ⟨2*τ,by positivity⟩ z := by
  simp only [DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel,
    DifferentialGeometry.Analysis.Parabolic.Euclidean.heatScale,
    DifferentialGeometry.Analysis.Parabolic.Euclidean.baseHeat,
    DifferentialGeometry.Analysis.Parabolic.Euclidean.baseHeatMass,
    Module.finrank_self, Nat.cast_one, pow_one, smul_eq_mul, Real.norm_eq_abs,
    sq_abs, gaussianPDFReal]
  rw [Real.rpow_div_two_eq_sqrt 1 (by positivity), Real.rpow_one]
  have he : -(4 : ℝ)⁻¹ * ((Real.sqrt τ)⁻¹*(z-m))^2 = -(z-m)^2/(2*(2*τ)) := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hτ.le]
    ring
  rw [he, ← mul_assoc, ← mul_inv_rev]
  congr 2
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ)≤Real.pi / (4 : ℝ)⁻¹)]
  congr 1
  change Real.pi / (4 : ℝ)⁻¹ * τ = 2*Real.pi*(2*τ)
  ring

/-- Equality of the actual Gaussian and native Euclidean heat-kernel measures. -/
theorem gaussianReal_eq_euclidean_heatKernel_measure {τ : ℝ} (hτ : 0 < τ) (m : ℝ) :
    gaussianReal m ⟨2*τ,by positivity⟩ =
      volume.withDensity (fun z => ENNReal.ofReal
        (DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel τ (z-m))) := by
  have hv : (⟨2*τ,by positivity⟩ : ℝ≥0) ≠ 0 := by
    intro he
    have h := congrArg (fun v : ℝ≥0 => (v : ℝ)) he
    change 2*τ=0 at h
    linarith
  rw [gaussianReal_of_var_ne_zero m hv]
  congr 1
  funext z
  rw [euclidean_heatKernel_eq_gaussianPDFReal hτ]
  rfl
end ProbabilityTheory
namespace ProbabilityTheory

/-- The actual pinned one-dimensional heat-kernel probability at a positive time gap. -/
def euclideanHeatKernelProbability (τ : ℝ) (hτ : 0 < τ) (m : ℝ) : ProbabilityMeasure ℝ :=
  ⟨volume.withDensity (fun z => ENNReal.ofReal
    (DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel τ (z-m))), by
      rw [← gaussianReal_eq_euclidean_heatKernel_measure hτ]
      exact instIsProbabilityMeasureGaussianReal m _⟩

/-- The native Euclidean probability uses exactly the pinned heat-kernel density. -/
theorem coe_euclideanHeatKernelProbability (τ : ℝ) (hτ : 0 < τ) (m : ℝ) :
    (euclideanHeatKernelProbability τ hτ m : Measure ℝ) =
      volume.withDensity (fun z => ENNReal.ofReal
        (DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel τ (z-m))) := rfl

/-- Identification of the native heat-kernel probability with its variance-two-gap Gaussian. -/
theorem euclideanHeatKernelProbability_eq_gaussian (τ : ℝ) (hτ : 0 < τ) (m : ℝ) :
    euclideanHeatKernelProbability τ hτ m =
      (gaussianReal m (2*τ).toNNReal).toProbabilityMeasure := by
  apply ProbabilityMeasure.toMeasure_injective
  change volume.withDensity (fun z => ENNReal.ofReal
    (DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel τ (z-m))) =
      gaussianReal m (2*τ).toNNReal
  rw [Real.toNNReal_of_nonneg (show 0 ≤ 2*τ by positivity)]
  exact (gaussianReal_eq_euclidean_heatKernel_measure hτ m).symm

/-- Every positive gap and displacement attain the profile in the one-dimensional Euclidean
model. -/
theorem euclideanHeatKernelProbability_totalVariation (τ : ℝ) (hτ : 0 < τ) (m n : ℝ) :
    ProbabilityMeasure.totalVariationDist
      (euclideanHeatKernelProbability τ hτ m) (euclideanHeatKernelProbability τ hτ n) =
      2*cdf (gaussianReal 0 1) (|m-n|/(2*Real.sqrt (2*τ)))-1 := by
  have hv : (2*τ).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (show 0 < 2*τ by positivity)).ne'
  rw [euclideanHeatKernelProbability_eq_gaussian, euclideanHeatKernelProbability_eq_gaussian]
  simpa only [Real.coe_toNNReal (2*τ) (by positivity)] using
    totalVariationDist_gaussianReal_eq_standard m n hv

/-- No smaller linear coefficient works for every positive one-dimensional Euclidean
displacement. -/
theorem euclidean_heatKernel_totalVariation_linear_coefficient_le
    (τ : ℝ) (hτ : 0 < τ) {C : ℝ}
    (hC : ∀ d : ℝ, 0 < d →
      ProbabilityMeasure.totalVariationDist
        (euclideanHeatKernelProbability τ hτ 0) (euclideanHeatKernelProbability τ hτ d) ≤ C*d) :
    1/(2*Real.sqrt (Real.pi*τ)) ≤ C := by
  have hv : (2*τ).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (show 0 < 2*τ by positivity)).ne'
  have h := gaussian_totalVariation_linear_coefficient_le hv (C := C) (fun d hd => by
    simpa only [euclideanHeatKernelProbability_eq_gaussian] using hC d hd)
  have hsqrt : Real.sqrt (2*Real.pi)*Real.sqrt (2*τ) = 2*Real.sqrt (Real.pi*τ) := by
    rw [← Real.sqrt_mul (by positivity)]
    calc
      _ = Real.sqrt (4*(Real.pi*τ)) := by congr 1; ring
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num),show Real.sqrt 4=2 by
          rw [show (4 : ℝ)=(2 : ℝ) ^ 2 by norm_num,Real.sqrt_sq (by norm_num)]]
  rw [Real.coe_toNNReal (2*τ) (by positivity)] at h
  rwa [hsqrt] at h
end ProbabilityTheory
