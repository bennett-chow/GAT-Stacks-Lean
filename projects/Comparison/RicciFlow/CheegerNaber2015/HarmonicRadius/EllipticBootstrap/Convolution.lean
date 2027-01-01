/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.Kernel
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.Quotient

/-! # Derivatives and Hölder bounds for convolution by a nonnegative unit-mass kernel -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal ContDiff Convolution
namespace DifferentialGeometry.HarmonicRadius

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def kernelAverage (η : E → ℝ) (f : E → F) (x : E) : F := ∫ z, η z • f (x - z)

theorem kernelAverage_eq_convolution (η : E → ℝ) (f : E → F) :
    kernelAverage η f = η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := rfl

theorem kernelAverage_comm (η f : E → ℝ) : kernelAverage η f = kernelAverage f η := by
  ext x
  rw [kernelAverage_eq_convolution, convolution_lsmul_swap]
  simp only [kernelAverage, smul_eq_mul, mul_comm]

theorem contDiff_kernelAverage {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    {f : E → F} (hf : Continuous f) : ContDiff ℝ ∞ (kernelAverage η f) :=
  hc.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ) hη hf.locallyIntegrable

theorem hasCompactSupport_kernelAverage {η : E → ℝ} (hη : HasCompactSupport η)
    {f : E → F} (hf : HasCompactSupport f) : HasCompactSupport (kernelAverage η f) :=
  hη.convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) hf

theorem fderiv_kernelAverage {η : E → ℝ} (hη : Continuous η) {f : E → F}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (x : E) :
    fderiv ℝ (kernelAverage η f) x = kernelAverage η (fderiv ℝ f) x := by
  rw [kernelAverage_eq_convolution,
    (hfc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hη.locallyIntegrable hf x).fderiv]
  rfl

theorem directional_kernelAverage {η f : E → ℝ} (hη : Continuous η)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (b : E) :
    (fun x => fderiv ℝ (kernelAverage η f) x b) = kernelAverage η (fun x => fderiv ℝ f x b) := by
  ext x
  rw [kernelAverage_eq_convolution,
    (hfc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hη.locallyIntegrable hf x).fderiv]
  exact convolution_precompR_apply (L := ContinuousLinearMap.lsmul ℝ ℝ)
    hη.locallyIntegrable (hfc.fderiv ℝ) (hf.continuous_fderiv one_ne_zero) x b

theorem directional_kernelAverage_left {η f : E → ℝ} (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) (hf : Continuous f) (b : E) :
    (fun x => fderiv ℝ (kernelAverage η f) x b) = kernelAverage (fun x => fderiv ℝ η x b) f := by
  rw [kernelAverage_comm η f, directional_kernelAverage hf hη hc, kernelAverage_comm f]

theorem integrable_kernelAverage_integrand {η : E → ℝ} (hη : Continuous η)
    (hc : HasCompactSupport η) {f : E → F} (hf : Continuous f) (x : E) :
    Integrable (fun z => η z • f (x - z)) :=
  (hη.smul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    hc.smul_right

theorem norm_kernelAverage_le {η : E → ℝ} (hη : Integrable η) (hn : ∀ z, 0 ≤ η z)
    (hI : (∫ z, η z) = 1) {f : E → F} {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (x : E) :
    ‖kernelAverage η f x‖ ≤ M := by
  calc
    _ ≤ ∫ z, η z * M := by
      apply norm_integral_le_of_norm_le (hη.mul_const M)
      filter_upwards with z
      rw [norm_smul, Real.norm_of_nonneg (hn z)]
      exact mul_le_mul_of_nonneg_left (hM _) (hn z)
    _ = _ := by rw [integral_mul_const, hI, one_mul]

theorem holderWith_kernelAverage {η : E → ℝ} (hη : Continuous η)
    (hc : HasCompactSupport η)
    (hn : ∀ z, 0 ≤ η z) (hI : (∫ z, η z) = 1) {f : E → F} (hf : Continuous f)
    {K α : ℝ≥0} (hH : HolderWith K α f) : HolderWith K α (kernelAverage η f) := by
  rw [holderWith_iff_dist_bound]
  intro x y
  rw [dist_eq_norm, kernelAverage, kernelAverage,
    ← integral_sub (integrable_kernelAverage_integrand hη hc hf x)
      (integrable_kernelAverage_integrand hη hc hf y)]
  let M := (K : ℝ) * dist x y ^ (α : ℝ)
  calc
    _ ≤ ∫ z, η z * M := by
      apply norm_integral_le_of_norm_le ((hη.integrable_of_hasCompactSupport hc).mul_const M)
      filter_upwards with z
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hn z), ← dist_eq_norm]
      apply mul_le_mul_of_nonneg_left _ (hn z)
      simpa only [M, dist_sub_right] using hH.dist_le (x - z) (y - z)
    _ = _ := by rw [integral_mul_const, hI, one_mul]

end DifferentialGeometry.HarmonicRadius
