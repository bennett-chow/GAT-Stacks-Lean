/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Integral.SqrtProduct

/-! # Weighted Cauchy--Schwarz for the actual vector integral -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace RicciFlow.Analysis.Integration.Integral
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integrable positive weight and reciprocal weighted energy control the
actual vector integral. Integrability of the vector is a conclusion. -/
theorem integrable_and_norm_integral_sq_le_weighted {w : X → ℝ} {v : X → F}
    (hw : Integrable w μ) (hwpos : ∀ᵐ x ∂μ, 0 < w x)
    (hv : AEStronglyMeasurable v μ)
    (he : Integrable (fun x => ‖v x‖ ^ 2 / w x) μ) :
    Integrable v μ ∧ ‖∫ x, v x ∂μ‖ ^ 2 ≤
      (∫ x, w x ∂μ) * (∫ x, ‖v x‖ ^ 2 / w x ∂μ) := by
  have hw0 := hwpos.mono fun _ hx => hx.le
  have he0 : ∀ᵐ x ∂μ, 0 ≤ ‖v x‖ ^ 2 / w x :=
    hwpos.mono fun x hx => div_nonneg (sq_nonneg _) hx.le
  have hb : ∀ᵐ x ∂μ, ‖v x‖ ^ 2 ≤ w x * (‖v x‖ ^ 2 / w x) := by
    filter_upwards [hwpos] with x hx
    rw [mul_div_cancel₀ _ hx.ne']
  obtain ⟨hvn, hcs⟩ := integrable_and_abs_integral_le_of_sq_le_mul hw he hw0 he0 hv.norm hb
  have hvi : Integrable v μ := hvn.mono' hv (Eventually.of_forall fun _ => le_rfl)
  have hle : ‖∫ x, v x ∂μ‖ ≤
      Real.sqrt (∫ x, w x ∂μ) * Real.sqrt (∫ x, ‖v x‖ ^ 2 / w x ∂μ) :=
    (norm_integral_le_integral_norm v).trans ((le_abs_self _).trans hcs)
  refine ⟨hvi, ?_⟩
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))).mpr hle
  rwa [mul_pow, Real.sq_sqrt (integral_nonneg_of_ae hw0),
    Real.sq_sqrt (integral_nonneg_of_ae he0)] at hs

end RicciFlow.Analysis.Integration.Integral
