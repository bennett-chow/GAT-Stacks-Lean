/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Integral.CutoffFatou
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # One-sided control and cutoff flux establish absolute integrability -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.Analysis.Integration.Integral
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- An integrable lower majorant and uniformly bounded cutoff integrals imply
absolute integrability. The signed function is not integrated globally beforehand. -/
theorem integrable_of_lower_bound_and_cutoff_integrals
    {f v : X → ℝ} {χ : ℕ → X → ℝ} {C : ℝ}
    (hf : AEStronglyMeasurable f μ) (hv : Integrable v μ)
    (hv0 : ∀ᵐ x ∂μ, 0 ≤ v x) (hlower : ∀ᵐ x ∂μ, -v x ≤ f x)
    (hχm : ∀ j, AEStronglyMeasurable (χ j) μ)
    (hχ : ∀ j, ∀ᵐ x ∂μ, χ j x ∈ Icc (0 : ℝ) 1)
    (hi : ∀ j, Integrable (fun x => χ j x * f x) μ)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j => χ j x) atTop (𝓝 1))
    (hb : ∀ j, (∫ x, χ j x * f x ∂μ) ≤ C) : Integrable f μ := by
  have hvχ (j : ℕ) : Integrable (fun x => χ j x * v x) μ :=
    hv.bdd_mul (hχm j) ((hχ j).mono fun x hx => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2)
  have hvle (j : ℕ) : (∫ x, χ j x * v x ∂μ) ≤ ∫ x, v x ∂μ := by
    apply integral_mono_ae (hvχ j) hv
    filter_upwards [hχ j, hv0] with x hx hy
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hx.2 hy
  have hF := integrable_nonneg_of_cutoff_integral_bound
    (f := fun x => f x + v x) (χ := χ) (C := C + ∫ x, v x ∂μ)
    (hf.add hv.aestronglyMeasurable)
    (hlower.mono fun x hx => by linarith only [hx])
    (fun j => (hχ j).mono fun x hx => hx.1)
    (fun j => by
      have hh : Integrable (fun x => χ j x * f x + χ j x * v x) μ :=
        (hi j).add (hvχ j)
      simpa only [mul_add] using hh) hl (fun j => by
      simp_rw [mul_add]
      rw [integral_add (hi j) (hvχ j)]
      exact add_le_add (hb j) (hvle j))
  exact (hF.1.sub hv).congr (Eventually.of_forall fun x => by simp)

/-- Bounded cutoffs converging to one preserve the integral of an already
integrable signed function. -/
theorem integral_cutoff_tendsto
    {f : X → ℝ} {χ : ℕ → X → ℝ} (hf : Integrable f μ)
    (hχm : ∀ j, AEStronglyMeasurable (χ j) μ)
    (hχ : ∀ j, ∀ᵐ x ∂μ, χ j x ∈ Icc (0 : ℝ) 1)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j => χ j x) atTop (𝓝 1)) :
    Tendsto (fun j => ∫ x, χ j x * f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence
    (F := fun j x => χ j x * f x) (fun x => ‖f x‖)
    (fun j => (hχm j).mul hf.aestronglyMeasurable) hf.norm
  · intro j
    filter_upwards [hχ j] with x hx
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hx.1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hx.2 (norm_nonneg (f x))
  · exact hl.mono fun x hx => by simpa only [one_mul] using hx.mul_const (f x)

/-- Zero signed mass and an integrable lower majorant control the full absolute
mass; no cancellation is used to assert integrability. -/
theorem integral_abs_le_twice_lower_majorant
    {f v : X → ℝ} (hf : Integrable f μ) (hv : Integrable v μ)
    (hv0 : ∀ᵐ x ∂μ, 0 ≤ v x) (hlower : ∀ᵐ x ∂μ, -v x ≤ f x)
    (hzero : (∫ x, f x ∂μ) = 0) : (∫ x, |f x| ∂μ) ≤ 2 * ∫ x, v x ∂μ := by
  have hle : (∫ x, |f x| ∂μ) ≤ ∫ x, f x + 2 * v x ∂μ := by
    apply integral_mono_ae hf.abs (hf.add (hv.const_mul 2))
    filter_upwards [hv0, hlower] with x hx hy
    change |f x| ≤ f x + 2 * v x
    exact abs_le.mpr ⟨by linarith only [hy], by linarith only [hx]⟩
  rw [integral_add hf (hv.const_mul 2), integral_const_mul, hzero, zero_add] at hle
  exact hle

end RicciFlow.Analysis.Integration.Integral
