/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Recovering an integrable density from uniformly bounded cutoff integrals -/

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology ENNReal
namespace MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Bounded integrals of nonnegative cutoffs tending to one imply integrability
of the density and convergence of the cutoff integrals to its full integral.
No monotonicity of the cutoffs, finite ambient measure or prior global
integrability of the density is assumed. -/
theorem integrable_and_tendsto_integral_of_bounded_cutoff_integrals
    {f : α → ℝ} {χ : ℕ → α → ℝ} {C : ℝ}
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hχ : ∀ n, ∀ᵐ x ∂μ, χ n x ∈ Icc (0 : ℝ) 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hi : ∀ n, Integrable (fun x => χ n x * f x) μ)
    (hb : ∀ n, (∫ x, χ n x * f x ∂μ) ≤ C) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C ∧
      Tendsto (fun n => ∫ x, χ n x * f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hF0 (n : ℕ) : ∀ᵐ x ∂μ, 0 ≤ χ n x * f x := by
    filter_upwards [hχ n, hf0] with x hx hf
    exact mul_nonneg hx.1 hf
  have hF : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x * f x) atTop (𝓝 (f x)) := by
    filter_upwards [hlim] with x hx
    simpa only [one_mul] using hx.mul_const (f x)
  have hm : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).aestronglyMeasurable) hF
  have hfatou : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤
      Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal (χ n x * f x) ∂μ) atTop := by
    calc
      _ = ∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal (χ n x * f x)) atTop ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hF] with x hx
        exact (ENNReal.continuous_ofReal.tendsto (f x) |>.comp hx).liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le' fun n => (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hbound : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C := by
    apply hfatou.trans
    apply liminf_le_of_frequently_le'
    apply Filter.Frequently.of_forall
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hF0 n)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hfi : Integrable f μ := ⟨hm, (hasFiniteIntegral_iff_ofReal hf0).mpr
    (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  have hC : 0 ≤ C := (integral_nonneg_of_ae (hF0 0)).trans (hb 0)
  refine ⟨hfi, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae hf0 hm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal hC)
  · apply tendsto_integral_of_dominated_convergence f
      (fun n => (hi n).aestronglyMeasurable) hfi _ hF
    intro n
    filter_upwards [hχ n, hf0] with x hx hf
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1 hf)]
    exact mul_le_of_le_one_left hf hx.2
end MeasureTheory
