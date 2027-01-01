/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Integrating the two original excess corrections -/
noncomputable section
open Set Filter
open scoped Topology
namespace MeasureTheory

private lemma integral_tendsto_of_norm_error
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {l : Filter ℝ}
    (U : ℝ → Ω → ℝ) (f : Ω → ℝ) (hf : Integrable f μ)
    (hUi : ∀ᶠ h in l, Integrable (U h) μ)
    (hUl : Tendsto (fun h => ∫ x, ‖U h x - f x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun h => ∫ x, U h x ∂μ) l (𝓝 (∫ x, f x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hUi, hUl.eventually (gt_mem_nhds hε)] with h hi hh
  calc
    dist (∫ x, U h x ∂μ) (∫ x, f x ∂μ) = ‖∫ x, U h x - f x ∂μ‖ := by
      rw [Real.dist_eq, integral_sub hi hf, Real.norm_eq_abs]
    _ ≤ ∫ x, ‖U h x - f x‖ ∂μ := norm_integral_le_integral_norm _
    _ < ε := hh

/-- The energy quotient minus twice the signed mass quotient has the opposite limiting rate. -/
theorem integrated_two_quotient_correction
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {l : Filter ℝ}
    (U V : ℝ → Ω → ℝ) (f : Ω → ℝ) (hf : Integrable f μ)
    (hUi : ∀ᶠ h in l, Integrable (U h) μ)
    (hVi : ∀ᶠ h in l, Integrable (V h) μ)
    (hUl : Tendsto (fun h => ∫ x, ‖U h x - f x‖ ∂μ) l (𝓝 0))
    (hVl : Tendsto (fun h => ∫ x, ‖V h x - f x‖ ∂μ) l (𝓝 0)) :
    (∀ᶠ h in l, Integrable (fun x => U h x - 2 * V h x) μ) ∧
    Tendsto (fun h => ∫ x, U h x - 2 * V h x ∂μ) l (𝓝 (-(∫ x, f x ∂μ))) := by
  have hU := integral_tendsto_of_norm_error μ U f hf hUi hUl
  have hV := integral_tendsto_of_norm_error μ V f hf hVi hVl
  refine ⟨?_, ?_⟩
  · filter_upwards [hUi, hVi] with h hu hv
    exact hu.sub (hv.const_mul 2)
  · have ht := hU.sub (hV.const_mul 2)
    have he : (∫ x, f x ∂μ) - 2 * (∫ x, f x ∂μ) = -(∫ x, f x ∂μ) := by ring
    rw [he] at ht
    apply ht.congr'
    filter_upwards [hUi, hVi] with h hu hv
    rw [integral_sub hu (hv.const_mul 2), integral_const_mul]

end MeasureTheory
