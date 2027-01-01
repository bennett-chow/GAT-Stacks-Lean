/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.Convolution

/-! # Uniform approximation of a Hölder field by the scaled kernels -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
namespace DifferentialGeometry.HarmonicRadius

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem norm_scaledKernel_average_sub_le {α K : ℝ≥0} {f : E → F} (hf : Continuous f)
    (hH : HolderWith K α f) {ε : ℝ} (hε : 0 < ε) (x : E) :
    ‖kernelAverage (scaledKernel n ε) f x - f x‖ ≤ K * ε ^ (α : ℝ) := by
  let η := scaledKernel n ε
  have hc := scaledKernel_compact (n := n) hε
  have hcont := (scaledKernel_smooth (n := n) ε).continuous
  have hInt := hcont.integrable_of_hasCompactSupport hc (μ := volume)
  have heq : (∫ z, η z • f x) = f x := by
    rw [integral_smul_const, integral_scaledKernel hε, one_smul]
  rw [kernelAverage, ← heq, ← integral_sub (integrable_kernelAverage_integrand hcont hc hf x)
    (hInt.smul_const _)]
  let M := (K : ℝ) * ε ^ (α : ℝ)
  calc
    _ ≤ ∫ z, η z * M := by
      apply norm_integral_le_of_norm_le (hInt.mul_const M)
      filter_upwards with z
      have hn := scaledKernel_nonneg hε z
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hn]
      by_cases hz : η z = 0
      · simp [η] at hz ⊢; simp [hz]
      · have hz' := (scaledKernel_tsupport hε)
          (subset_tsupport η (show z ∈ Function.support η from hz))
        have he := mem_closedBall_zero_iff.mp hz'
        apply mul_le_mul_of_nonneg_left _ hn
        rw [← dist_eq_norm]
        refine (hH.dist_le (x - z) x).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact Real.rpow_le_rpow (norm_nonneg _) he α.coe_nonneg
    _ = _ := by rw [integral_mul_const, integral_scaledKernel hε, one_mul]

theorem tendstoUniformly_scaledKernel_average {α K : ℝ≥0} (hα : 0 < α) {f : E → F}
    (hf : Continuous f) (hH : HolderWith K α f) {ε : ℕ → ℝ} (he : ∀ s, 0 < ε s)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    TendstoUniformly (fun s => kernelAverage (scaledKernel n (ε s)) f) f atTop := by
  have hp := hlim.rpow_const (p := (α : ℝ)) (Or.inr α.coe_nonneg)
  rw [Real.zero_rpow (show (α : ℝ) ≠ 0 from ne_of_gt hα)] at hp
  have ht := hp.const_mul (K : ℝ)
  rw [mul_zero] at ht
  rw [Metric.tendstoUniformly_iff]
  intro d hd
  filter_upwards [ht.eventually_lt_const hd] with s hs x
  rw [dist_comm, dist_eq_norm]
  exact (norm_scaledKernel_average_sub_le hf hH (he s) x).trans_lt hs

end DifferentialGeometry.HarmonicRadius
