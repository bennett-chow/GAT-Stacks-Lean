/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Measurable weighted entropy under uniform local rescaling

Uniform density and Jacobian limits on a finite-measure set suffice for the
entropy integral. The moving weights need only be measurable through the actual
integrand, uniformly bounded eventually and pointwise convergent on that set.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.Analysis.Integration

/-- Uniform local density and Jacobian limits pass through real entropy and
bounded measurable moving weights. Signed densities and weights are allowed. -/
theorem tendsto_setIntegral_entropy_of_uniform
    {ι X : Type*} [MeasurableSpace X] {l : Filter ι} [l.IsCountablyGenerated]
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (Z B W : ι → X → ℝ) (G : X → ℝ) {w₀ C : ℝ}
    (hZ : TendstoUniformlyOn Z G l S)
    (hG : ∀ x ∈ S, |G x| ≤ 1)
    (hB : TendstoUniformlyOn B (fun _ => (1 : ℝ)) l S)
    (hW : ∀ x ∈ S, Tendsto (fun i => W i x) l (𝓝 w₀))
    (hWbound : ∀ᶠ i in l, ∀ x ∈ S, |W i x| ≤ C)
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable
      (fun x => B i x * -(Z i x * Real.log (Z i x)) * W i x) (μ.restrict S)) :
    Tendsto (fun i => ∫ x in S, B i x * -(Z i x * Real.log (Z i x)) * W i x ∂μ)
      l (𝓝 (∫ x in S, -(G x * Real.log (G x)) * w₀ ∂μ)) := by
  let : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hμ.lt_top⟩
  obtain ⟨H, hH⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_mul_log.continuousOn : ContinuousOn (fun z : ℝ => z * Real.log z) (Icc (-2) 2))
  have hz2 : ∀ᶠ i in l, ∀ x ∈ S, |Z i x| ≤ 2 := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hZ) 1 zero_lt_one] with i hi x hx
    have hdist : |G x - Z i x| < 1 := by simpa only [Real.dist_eq] using hi x hx
    have htri := abs_add_le (Z i x - G x) (G x)
    rw [sub_add_cancel, abs_sub_comm] at htri
    linarith [hG x hx]
  have hb2 : ∀ᶠ i in l, ∀ x ∈ S, |B i x| ≤ 2 := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hB) 1 zero_lt_one] with i hi x hx
    have hdist : |1 - B i x| < 1 := by simpa only [Real.dist_eq] using hi x hx
    have htri := abs_add_le (B i x - 1) (1 : ℝ)
    rw [sub_add_cancel, abs_sub_comm, abs_one] at htri
    linarith
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : X => 2 * max H 0 * C)
  · exact hmeas
  · filter_upwards [hz2, hb2, hWbound] with i hiZ hiB hiW
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
    have hz : Z i x ∈ Icc (-2 : ℝ) 2 := abs_le.mp (hiZ x hx)
    have he : |Z i x * Real.log (Z i x)| ≤ max H 0 := (hH _ hz).trans (le_max_left _ _)
    exact mul_le_mul (mul_le_mul (hiB x hx) he (abs_nonneg _) (by norm_num))
      (hiW x hx) (abs_nonneg _) (mul_nonneg (by norm_num) (le_max_right _ _))
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem hS] with x hx
    have he := Real.continuous_mul_log.continuousAt.tendsto.comp (hZ.tendsto_at hx)
    simpa only [one_mul, Function.comp_def] using ((hB.tendsto_at hx).mul he.neg).mul (hW x hx)

end RicciFlow.Analysis.Integration
