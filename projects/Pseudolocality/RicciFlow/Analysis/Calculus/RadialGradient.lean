/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # The actual gradient of a scalar radial function away from the origin -/
set_option autoImplicit false
noncomputable section
open InnerProductSpace
namespace RicciFlow.Analysis.Calculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Exact norm differential in a real Hilbert space at a nonzero point. -/
theorem hasFDerivAt_norm_inner {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  convert h using 1
  · funext y
    exact (Real.sqrt_sq (norm_nonneg y)).symm
  · rw [Real.sqrt_sq (norm_nonneg x)]
    ext y
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp

/-- Radial gradient formula at each positive differentiable radius. -/
theorem gradient_comp_norm {φ : ℝ → ℝ} {x : E} (hx : x ≠ 0)
    (hφ : DifferentiableAt ℝ φ ‖x‖) :
    gradient (fun y : E => φ ‖y‖) x = (deriv φ ‖x‖ / ‖x‖) • x := by
  have hd := hφ.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_norm_inner hx)
  change (toDual ℝ E).symm (fderiv ℝ (φ ∘ (fun y : E => ‖y‖)) x) = _
  rw [hd.fderiv, smul_smul, div_eq_mul_inv, map_smul]
  congr 1
  exact (toDual ℝ E).symm_apply_apply x

/-- The norm of the actual radial gradient is the absolute scalar derivative. -/
theorem norm_gradient_comp_norm {φ : ℝ → ℝ} {x : E} (hx : x ≠ 0)
    (hφ : DifferentiableAt ℝ φ ‖x‖) :
    ‖gradient (fun y : E => φ ‖y‖) x‖ = |deriv φ ‖x‖| := by
  rw [gradient_comp_norm hx hφ, norm_smul, Real.norm_eq_abs, abs_div,
    abs_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

end RicciFlow.Analysis.Calculus
