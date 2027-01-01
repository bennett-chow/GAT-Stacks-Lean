/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.RadialChart
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Pulling the model shell form through the actual Euclidean radius map -/

open Manifold
open scoped ContDiff Manifold Topology
noncomputable section
namespace BryantBlueprint

/-- Unit radial direction at a nonzero point. -/
def radialDirection (x : Euc 4) := ‖x‖⁻¹ • x

theorem norm_radialDirection {x : Euc 4} (hx : 0 < ‖x‖) : ‖radialDirection x‖ = 1 := by
  simp [radialDirection, norm_smul, ne_of_gt hx]

theorem radialDirection_radialMap {σ : ℝ → ℝ} {x : Euc 4} (hx : 0 < ‖x‖) (hσ : 0 < σ ‖x‖) :
    radialDirection (radialMap σ x) = radialDirection x := by
  unfold radialDirection
  rw [norm_radialMap hx hσ.le, radialMap, smul_smul]
  congr 1
  field_simp

/-- Linear map acting by β on the radial line and by α on its orthogonal complement. -/
def radialAction (ν : Euc 4) (α β : ℝ) (v : Euc 4) :=
  α • v + ((β - α) * inner ℝ ν v) • ν

theorem inner_radialAction (ν : Euc 4) {α β : ℝ} (hν : ‖ν‖ = 1) (v : Euc 4) :
    inner ℝ ν (radialAction ν α β v) = β * inner ℝ ν v := by
  simp [radialAction, inner_add_right, real_inner_smul_right, hν]
  ring

theorem radialAction_inner (ν : Euc 4) {α β : ℝ} (hν : ‖ν‖ = 1) (v w : Euc 4) :
    inner ℝ (radialAction ν α β v) (radialAction ν α β w) =
      α ^ 2 * inner ℝ v w + (β ^ 2 - α ^ 2) * (inner ℝ ν v * inner ℝ ν w) := by
  simp only [radialAction, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
  rw [real_inner_comm v ν]
  ring

/-- The Fréchet derivative of radius is contraction with the outward unit direction. -/
theorem hasFDerivAt_euclidean_norm {x : Euc 4} (hx : 0 < ‖x‖) :
    HasFDerivAt (norm : Euc 4 → ℝ) (innerSL ℝ (radialDirection x)) x := by
  have hs := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (sq_pos_of_pos hx).ne'
  have he : (fun y : Euc 4 => Real.sqrt (‖y‖ ^ 2)) = norm :=
    funext fun y => Real.sqrt_sq (norm_nonneg y)
  rw [he, Real.sqrt_sq (norm_nonneg x)] at hs
  convert hs using 1
  ext v
  simp only [radialDirection, innerSL_apply_apply, real_inner_smul_left,
    smul_apply, smul_eq_mul]
  field_simp
  simp [two_smul, mul_two]

/-- The differential of the chart change has its actual radial and angular eigenvalues. -/
theorem fderiv_radialMap_apply {σ : ℝ → ℝ} {x : Euc 4} {σ' : ℝ} (hx : 0 < ‖x‖)
    (hσ : HasDerivAt σ σ' ‖x‖) (v : Euc 4) :
    fderiv ℝ (radialMap σ) x v =
      radialAction (radialDirection x) (σ ‖x‖ / ‖x‖) σ' v := by
  have hratio := hσ.div (hasDerivAt_id ‖x‖) hx.ne'
  have hg := (hratio.comp_hasFDerivAt x (hasFDerivAt_euclidean_norm hx)).fun_smul (hasFDerivAt_id x)
  change fderiv ℝ (fun y : Euc 4 => ((σ / id) ∘ norm) y • id y) x v = _
  rw [hg.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, innerSL_apply_apply,
    Function.comp_apply, Pi.div_apply, id_eq, mul_one, radialAction, radialDirection,
    real_inner_smul_left, smul_smul]
  field_simp

/-- The model contribution is exactly the Euclidean metric under the mass coordinate.
Here u b = r and u² σ′² = 1 − B are the geometric flattening identities at the same point. -/
theorem shellForm_flattened (B b σ : ℝ → ℝ) (c : ℝ) {x : Euc 4} {σ' u : ℝ}
    (hx : 0 < ‖x‖) (hs : 0 < σ ‖x‖) (hσ : HasDerivAt σ σ' ‖x‖)
    (hB : B (σ ‖x‖ + c) < 1) (hang : u * b (σ ‖x‖ + c) = ‖x‖)
    (hrad : u ^ 2 * σ' ^ 2 = 1 - B (σ ‖x‖ + c)) (v w : Euc 4) :
    u ^ 2 * shellForm B b c (radialMap σ x) (fderiv ℝ (radialMap σ) x v)
      (fderiv ℝ (radialMap σ) x w) = inner ℝ v w := by
  rw [fderiv_radialMap_apply hx hσ, fderiv_radialMap_apply hx hσ]
  change u ^ 2 * ((1 - B (‖radialMap σ x‖ + c))⁻¹ *
    (inner ℝ (radialDirection (radialMap σ x)) _ * inner ℝ (radialDirection (radialMap σ x)) _) +
    (b (‖radialMap σ x‖ + c) / ‖radialMap σ x‖) ^ 2 *
    (inner ℝ _ _ - inner ℝ (radialDirection (radialMap σ x)) _ *
      inner ℝ (radialDirection (radialMap σ x)) _)) = _
  rw [norm_radialMap hx hs.le, radialDirection_radialMap hx hs]
  simp only [inner_radialAction _ (norm_radialDirection hx),
    radialAction_inner _ (norm_radialDirection hx)]
  have h₁ : u ^ 2 * (1 - B (σ ‖x‖ + c))⁻¹ * σ' ^ 2 = 1 := by
    rw [mul_right_comm, hrad, mul_inv_cancel₀ (sub_pos.mpr hB).ne']
  have h₂ : u ^ 2 * (b (σ ‖x‖ + c) / σ ‖x‖) ^ 2 * (σ ‖x‖ / ‖x‖) ^ 2 = 1 := by
    field_simp
    nlinarith [congrArg (fun t : ℝ => t ^ 2) hang]
  linear_combination (inner ℝ (radialDirection x) v * inner ℝ (radialDirection x) w) * h₁ +
    (inner ℝ v w - inner ℝ (radialDirection x) v * inner ℝ (radialDirection x) w) * h₂

end BryantBlueprint
