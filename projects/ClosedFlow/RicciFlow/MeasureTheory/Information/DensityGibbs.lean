/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Gibbs variational bounds for density entropy

These results concern actual Bochner integrals of densities against a reference
measure. They retain all normalization and integrability assumptions, including
when the reference measure is not a probability measure. The motivating Ricci-flow
cell application must separately produce its density and prove its moment identity.
-/

set_option autoImplicit false

namespace Real
private theorem sub_le_mul_log_sub_mul_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * log a - a * log b := by
  rcases ha.eq_or_lt with ha | ha
  · subst a
    simpa using hb.le
  · have h := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos hb ha)) ha.le
    rw [log_div hb.ne' ha.ne'] at h
    have heq : a * (b / a - 1) = b - a := by field_simp
    rw [heq] at h
    nlinarith
end Real

namespace MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f q V : α → ℝ}

/-- The density form of Gibbs' inequality before normalization. The comparison
density is positive almost everywhere; zero values of the first density are allowed.
No finiteness assumption on the reference measure is needed. -/
theorem integral_mul_log_sub_ge_mass_sub
    (hf0 : 0 ≤ᵐ[μ] f) (hq0 : ∀ᵐ x ∂μ, 0 < q x)
    (hf : Integrable f μ) (hq : Integrable q μ)
    (hHf : Integrable (fun x => f x * Real.log (f x)) μ)
    (hfq : Integrable (fun x => f x * Real.log (q x)) μ) :
    (∫ x, f x ∂μ) - (∫ x, q x ∂μ) ≤
      (∫ x, f x * Real.log (f x) ∂μ) - ∫ x, f x * Real.log (q x) ∂μ := by
  have hpoint : ∀ᵐ x ∂μ, f x - q x ≤
      f x * Real.log (f x) - f x * Real.log (q x) := by
    filter_upwards [hf0, hq0] with x hfx hqx
    exact Real.sub_le_mul_log_sub_mul_log hfx hqx
  simpa only [Pi.sub_apply, integral_sub hf hq, integral_sub hHf hfq] using
    integral_mono_ae (hf.sub hq) (hHf.sub hfq) hpoint

/-- Exponential test functions give a variational lower bound for the entropy of
a probability density. The normalizer is the actual exponential integral, and the
reference measure may have arbitrary total mass. -/
theorem integral_mul_log_ge_gibbs
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ)
    (hHf : Integrable (fun x => f x * Real.log (f x)) μ)
    (hfV : Integrable (fun x => f x * V x) μ)
    (hfm : (∫ x, f x ∂μ) = 1)
    (hV : Integrable (fun x => Real.exp (V x)) μ)
    (hZ : 0 < ∫ x, Real.exp (V x) ∂μ) :
    (∫ x, f x * V x ∂μ) - Real.log (∫ x, Real.exp (V x) ∂μ) ≤
      ∫ x, f x * Real.log (f x) ∂μ := by
  let Z := ∫ x, Real.exp (V x) ∂μ
  let q := fun x => Real.exp (V x) / Z
  have hq : Integrable q μ := hV.div_const Z
  have hq0 : ∀ᵐ x ∂μ, 0 < q x :=
    Filter.Eventually.of_forall fun x => div_pos (Real.exp_pos _) hZ
  have hlog (x : α) : Real.log (q x) = V x - Real.log Z := by
    dsimp [q]
    rw [Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
  have hfq : Integrable (fun x => f x * Real.log (q x)) μ := by
    simp_rw [hlog, mul_sub]
    exact hfV.sub (hf.mul_const _)
  have hmass : (∫ x, q x ∂μ) = 1 := by
    dsimp [q]
    rw [integral_div, div_self hZ.ne']
  have hpair : (∫ x, f x * Real.log (q x) ∂μ) =
      (∫ x, f x * V x ∂μ) - Real.log Z := by
    simp_rw [hlog, mul_sub]
    rw [integral_sub hfV (hf.mul_const _), integral_mul_const, hfm, one_mul]
  have h := integral_mul_log_sub_ge_mass_sub hf0 hq0 hf hq hHf hfq
  rw [hfm, hmass, hpair] at h
  dsimp [Z] at h
  linarith

/-- The canonical normalized exponential density attains the Gibbs variational
bound. Both required integrability assumptions and positivity of its actual
normalizing integral are explicit. -/
theorem integral_mul_log_normalized_exp
    (hV : Integrable (fun x => Real.exp (V x)) μ)
    (hVV : Integrable (fun x => Real.exp (V x) * V x) μ)
    (hZ : 0 < ∫ x, Real.exp (V x) ∂μ) :
    (∫ x, (Real.exp (V x) / (∫ y, Real.exp (V y) ∂μ)) *
      Real.log (Real.exp (V x) / (∫ y, Real.exp (V y) ∂μ)) ∂μ) =
      (∫ x, Real.exp (V x) * V x ∂μ) / (∫ x, Real.exp (V x) ∂μ) -
        Real.log (∫ x, Real.exp (V x) ∂μ) := by
  let Z := ∫ x, Real.exp (V x) ∂μ
  have heq (x : α) : (Real.exp (V x) / Z) * Real.log (Real.exp (V x) / Z) =
      (Real.exp (V x) * V x) / Z - (Real.exp (V x) / Z) * Real.log Z := by
    rw [Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
    ring
  change (∫ x, (Real.exp (V x) / Z) * Real.log (Real.exp (V x) / Z) ∂μ) = _
  simp_rw [heq]
  rw [integral_sub (hVV.div_const Z) ((hV.div_const Z).mul_const _),
    integral_mul_const, integral_div, integral_div, div_self hZ.ne', one_mul]
end MeasureTheory
