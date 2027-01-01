/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Finite mass from uniformly bounded cutoff integrals -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.Analysis.Integration.Integral
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Nonnegative cutoff integrals with a uniform finite bound establish genuine
integrability of the limit. No monotonicity of the cutoffs is required. -/
theorem integrable_nonneg_of_cutoff_integral_bound
    {f : X → ℝ} {χ : ℕ → X → ℝ} {C : ℝ}
    (hf : AEStronglyMeasurable f μ) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hχ0 : ∀ j, ∀ᵐ x ∂μ, 0 ≤ χ j x)
    (hi : ∀ j, Integrable (fun x => χ j x * f x) μ)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j => χ j x) atTop (𝓝 1))
    (hb : ∀ j, (∫ x, χ j x * f x ∂μ) ≤ C) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  have hprod (j : ℕ) : ∀ᵐ x ∂μ, 0 ≤ χ j x * f x := by
    filter_upwards [hχ0 j, hf0] with x hx hy using mul_nonneg hx hy
  have hC : 0 ≤ C := (integral_nonneg_of_ae (hprod 0)).trans (hb 0)
  have hl' : ∀ᵐ x ∂μ, Tendsto (fun j => ENNReal.ofReal (χ j x * f x)) atTop
      (𝓝 (ENNReal.ofReal (f x))) := by
    filter_upwards [hl] with x hx
    simpa only [one_mul, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hx.mul_const (f x))
  have hlim : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤
      liminf (fun j => ∫⁻ x, ENNReal.ofReal (χ j x * f x) ∂μ) atTop := by
    calc
      _ = ∫⁻ x, liminf (fun j => ENNReal.ofReal (χ j x * f x)) atTop ∂μ :=
        lintegral_congr_ae (hl'.mono fun x hx => hx.liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le'
        (fun j => (hi j).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have hbound (j : ℕ) : (∫⁻ x, ENNReal.ofReal (χ j x * f x) ∂μ) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi j) (hprod j)]
    exact ENNReal.ofReal_le_ofReal (hb j)
  have hlimbound : liminf (fun j => ∫⁻ x, ENNReal.ofReal (χ j x * f x) ∂μ) atTop ≤
      ENNReal.ofReal C := by
    exact liminf_le_of_frequently_le (Eventually.of_forall hbound).frequently
  have hle := hlim.trans hlimbound
  have hfi : Integrable f μ := (lintegral_ofReal_ne_top_iff_integrable hf hf0).mp
    (ne_of_lt (hle.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨hfi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hf0] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hle

end RicciFlow.Analysis.Integration.Integral
