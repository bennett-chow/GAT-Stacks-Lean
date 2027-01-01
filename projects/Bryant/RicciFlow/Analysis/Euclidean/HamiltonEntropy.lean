/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Euclidean.SharpLogSobolevIntegrable

/-! # The sign of a Hamilton constant from the sharp Euclidean logarithmic Sobolev inequality -/
noncomputable section
open MeasureTheory
open scoped NNReal
namespace RicciFlow.Analysis.Euclidean
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- A normalized square-root density with the four-dimensional Hamilton identity
and canonical logarithmic potential cannot have a negative Nash constant. The common
shift b allows both identities to use the same integrable shifted first-moment density. -/
theorem nonneg_hamilton_constant_of_firstMoment {τ W b : ℝ} (hτ : 0 < τ) {K : ℝ≥0}
    {h J : E → ℝ} (hh : LipschitzWith K h)
    (hm : Integrable (fun x => h x ^ 2)) (h₁ : ∫ x, h x ^ 2 = 1)
    (hJ : Integrable J) (hmean : ∫ x, J x ≤ W + 2 + b)
    (hgrad : ∀ᵐ x, 4 * τ * ‖gradient h x‖ ^ 2 = J x - (W + b) * h x ^ 2)
    (hlog : ∀ᵐ x, h x ^ 2 * Real.log (h x ^ 2) =
      (b - 2 * Real.log (4 * Real.pi * τ)) * h x ^ 2 - J x) :
    0 ≤ W := by
  let e := fun x => ‖gradient h x‖^2
  let d := fun x => h x^2 * Real.log (h x^2)
  let a := b - 2*Real.log (4*Real.pi*τ)
  have hscale : 4*τ ≠ 0 := by positivity
  have hrhs : Integrable (fun x => J x - (W+b)*h x^2) := hJ.sub (hm.const_mul (W+b))
  have he : Integrable e := (hrhs.const_mul (4*τ)⁻¹).congr (hgrad.mono fun x hx => by
    change (4*τ)⁻¹ * (J x - (W+b)*h x^2) = ‖gradient h x‖^2
    rw [← hx,inv_mul_cancel_left₀ hscale])
  have hd : Integrable d := ((hm.const_mul a).sub hJ).congr (hlog.mono fun _ hx => hx.symm)
  have hE : 4*τ*(∫ x, e x) = (∫ x, J x) - (W+b) := by
    rw [← integral_const_mul]
    calc
      _ = ∫ x, J x - (W+b)*h x^2 := integral_congr_ae hgrad
      _ = _ := by rw [integral_sub hJ (hm.const_mul _),integral_const_mul,h₁,mul_one]
  have hD : (∫ x, d x) = a - ∫ x, J x := by
    calc
      _ = ∫ x, a*h x^2 - J x := integral_congr_ae hlog
      _ = _ := by rw [integral_sub (hm.const_mul _) hJ,integral_const_mul,h₁,mul_one]
  have hLS := sharp_logSobolev_of_lipschitz_integrable hτ hh hm he hd
  change 4*τ*(∫ x, e x) - (∫ x, d x) + _ ≥ _ at hLS
  rw [hE,hD,h₁,Real.log_one,mul_zero,add_zero,mul_one] at hLS
  norm_num only [Nat.cast_ofNat,show (4:ℝ)/2 = 2 by norm_num] at hLS
  dsimp only [a] at hLS
  linarith

end RicciFlow.Analysis.Euclidean
