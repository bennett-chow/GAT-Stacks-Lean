/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # The Cauchy transform: integrability, continuity and the first derivative

Source: `foundations/local-dolbeault-lemma.html`, sections `#cauchy-transform` and
`#differentiate`.

Let `f : ℂ → ℂ` have compact support and let `dA` be Lebesgue (area) measure on `ℂ = ℝ²`.
The Cauchy transform of `f` is, up to the factor `1/π`,
`u(z) = ∫ f(ζ) / (z - ζ) dA(ζ)`. The substitution `ζ = z - η`, which preserves area,
rewrites it as
`u(z) = ∫ f(z - η) / η dA(η)`.
In this form the singular kernel `1/η` stays fixed and only the smooth factor moves with `z`.

This file proves the first half of the page's argument.

* `locallyIntegrable_inv`: the kernel `η ↦ 1/η` is locally integrable on `ℂ`.
  Indeed `|1/η| = |η|^{-1}`, and in polar coordinates `dA = r dr dθ`, so over the disc
  of radius `R` the integral is `2π ∫₀^R r^{-1} r dr = 2πR < ∞`. The exponent `-1` is
  above the critical exponent `-2 = -dim ℝ²`.
* `continuous_integral_div`: if `f` is continuous with compact support, `u` is continuous.
* `fderiv_integral_div`: if `f` is `C¹` (over `ℝ`) with compact support, `u` is
  real-differentiable and, for every direction `v`,
  `Du(z) v = ∫ Df(z - η) v / η dA(η)`,
  that is, one may differentiate under the integral sign.

The two last statements are the convolution of the locally integrable kernel `1/η` with
the compactly supported function `f`, so they come from Mathlib's convolution theory.
The remaining step of the page, `∂̄u = π f`, needs the polar-coordinate limit over small
circles and is not treated here.
-/

namespace RicciFlow.Complex.CauchyTransform

open MeasureTheory

/-- The Cauchy kernel `η ↦ 1/η` is locally integrable for area measure on `ℂ`.
Its modulus is `‖η‖⁻¹ = ‖η‖ ^ (-1)`, and the exponent `-1` is larger than `-2`, minus
the real dimension of `ℂ`; this is the integrability threshold at the origin.
(At `η = 0` Lean sets `0⁻¹ = 0`; a single point has measure zero.) -/
theorem locallyIntegrable_inv :
    LocallyIntegrable (fun η : ℂ => η⁻¹) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
    (by simp [Complex.finrank_real_complex]) (by norm_num [Complex.finrank_real_complex]) ?_ ?_
  · refine Filter.Eventually.of_forall fun η => ?_
    rw [norm_inv, one_mul, Real.rpow_neg_one]
  · exact measurable_inv.aestronglyMeasurable

/-- The Cauchy transform written as a convolution: `∫ f(z - η) / η dA(η)` is the convolution
of the kernel `η ↦ η⁻¹` with `f` for complex multiplication, viewed as a real bilinear map. -/
theorem integral_div_eq_convolution (f : ℂ → ℂ) (z : ℂ) :
    (∫ η : ℂ, f (z - η) / η) =
      convolution (fun η : ℂ => η⁻¹) f (ContinuousLinearMap.mul ℝ ℂ) volume z := by
  rw [convolution_def]
  congr 1
  funext η
  rw [ContinuousLinearMap.mul_apply', div_eq_inv_mul]

/-- **Continuity of the Cauchy transform.** If `f : ℂ → ℂ` is continuous with compact
support, then `u(z) = ∫ f(z - η) / η dA(η)` is continuous. Compact support of `f` and local
integrability of `1/η` (`locallyIntegrable_inv`) make each integral finite, uniformly for `z`
in a compact set. -/
theorem continuous_integral_div (f : ℂ → ℂ) (hf : Continuous f) (hcs : HasCompactSupport f) :
    Continuous (fun z : ℂ => ∫ η : ℂ, f (z - η) / η) := by
  have h := hcs.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    locallyIntegrable_inv hf
  convert h using 1
  funext z
  exact integral_div_eq_convolution f z

/-- **Differentiation under the integral sign.** If `f : ℂ → ℂ` is `C¹` over `ℝ` with compact
support, then `u(z) = ∫ f(z - η) / η dA(η)` is real-differentiable at every `z`, and its
derivative in the direction `v` is `∫ Df(z - η) v / η dA(η)`. The `C¹` hypothesis gives a
continuous, compactly supported derivative `Df`, which is dominated on compact sets; the
kernel enters only through `locallyIntegrable_inv`. -/
theorem fderiv_integral_div (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f)
    (z : ℂ) :
    DifferentiableAt ℝ (fun w : ℂ => ∫ η : ℂ, f (w - η) / η) z ∧
      ∀ v : ℂ, fderiv ℝ (fun w : ℂ => ∫ η : ℂ, f (w - η) / η) z v =
        ∫ η : ℂ, fderiv ℝ f (z - η) v / η := by
  set L := ContinuousLinearMap.mul ℝ ℂ
  have hu : (fun w : ℂ => ∫ η : ℂ, f (w - η) / η) =
      convolution (fun η : ℂ => η⁻¹) f L volume := by
    funext w
    exact integral_div_eq_convolution f w
  have hD := hcs.hasFDerivAt_convolution_right L locallyIntegrable_inv hf z
  rw [hu]
  refine ⟨hD.differentiableAt, fun v => ?_⟩
  rw [hD.fderiv, convolution_def]
  have hint : Integrable (fun η : ℂ => (L.precompR ℂ) η⁻¹ (fderiv ℝ f (z - η))) volume :=
    (hcs.fderiv (𝕜 := ℝ)).convolutionExists_right (L.precompR ℂ) locallyIntegrable_inv
      (hf.continuous_fderiv one_ne_zero) z
  rw [ContinuousLinearMap.integral_apply hint]
  congr 1
  funext η
  simp [L, ContinuousLinearMap.precompR, div_eq_inv_mul]

end RicciFlow.Complex.CauchyTransform
