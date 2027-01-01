/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.AddBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Weighted energy and polarization of smooth scalar gradients -/

set_option autoImplicit false
noncomputable section
open Manifold Set Filter MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]

/-- Finite weighted gradient energies control both sum and difference, for
an arbitrary nonnegative measurable weight and Borel measure. -/
theorem integrable_weighted_gradient_add_sub
    (g : SmoothRiemannianMetric I M) {f h k : M → ℝ} {μ : Measure M}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hk : AEStronglyMeasurable k μ) (hk0 : ∀ᵐ x ∂μ, 0 ≤ k x)
    (hfi : Integrable (fun x => normGradSqFun g f x * k x) μ)
    (hhi : Integrable (fun x => normGradSqFun g h x * k x) μ) :
    let A := fun x => normGradSqFun g (fun y => f y + h y) x * k x
    let B := fun x => normGradSqFun g (fun y => f y - h y) x * k x
    Integrable A μ ∧ Integrable B μ ∧
      (∫ x, A x ∂μ) ≤ 2 * (∫ x, normGradSqFun g f x * k x ∂μ) +
        2 * (∫ x, normGradSqFun g h x * k x ∂μ) ∧
      (∫ x, B x ∂μ) ≤ 2 * (∫ x, normGradSqFun g f x * k x ∂μ) +
        2 * (∫ x, normGradSqFun g h x * k x ∂μ) := by
  intro A B
  let Q := fun x => 2 * (normGradSqFun g f x * k x) + 2 * (normGradSqFun g h x * k x)
  have hQi : Integrable Q μ := (hfi.const_mul 2).add (hhi.const_mul 2)
  have hbd : ∀ᵐ x ∂μ, 0 ≤ A x ∧ 0 ≤ B x ∧ A x ≤ Q x ∧ B x ≤ Q x := by
    filter_upwards [hk0] with x hx
    have he := normGradSqFun_add_add_sub g (hf.mdifferentiableAt (by simp))
      (hh.mdifferentiableAt (by simp)) (x := x)
    have ha := mul_nonneg (normGradSqFun_nonneg g (fun y => f y + h y) x) hx
    have hb := mul_nonneg (normGradSqFun_nonneg g (fun y => f y - h y) x) hx
    have heq : A x + B x = Q x := by
      change normGradSqFun g (fun y => f y + h y) x * k x +
        normGradSqFun g (fun y => f y - h y) x * k x =
          2 * (normGradSqFun g f x * k x) + 2 * (normGradSqFun g h x * k x)
      nlinarith only [congrArg (fun z : ℝ => z * k x) he]
    exact ⟨ha, hb, by linarith only [heq, hb], by linarith only [heq, ha]⟩
  have hAi : Integrable A μ := hQi.mono'
    (((normGradSqFun_contMDiff g (hf.add hh)).continuous.aestronglyMeasurable).mul hk)
    (hbd.mono fun x hx => by simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2.2.1)
  have hBi : Integrable B μ := hQi.mono'
    (((normGradSqFun_contMDiff g (hf.sub hh)).continuous.aestronglyMeasurable).mul hk)
    (hbd.mono fun x hx => by simpa only [Real.norm_eq_abs, abs_of_nonneg hx.2.1] using hx.2.2.2)
  have hQeq : (∫ x, Q x ∂μ) = 2 * (∫ x, normGradSqFun g f x * k x ∂μ) +
      2 * (∫ x, normGradSqFun g h x * k x ∂μ) := by
    rw [integral_add (hfi.const_mul 2) (hhi.const_mul 2), integral_const_mul, integral_const_mul]
  exact ⟨hAi, hBi, (integral_mono_ae hAi hQi (hbd.mono fun _ hx => hx.2.2.1)).trans_eq hQeq,
    (integral_mono_ae hBi hQi (hbd.mono fun _ hx => hx.2.2.2)).trans_eq hQeq⟩

/-- Finite weighted gradient energies imply integrability of the mixed
pairing and the exact integrated polarization identity. -/
theorem integrable_weighted_gradient_pairing_and_polarization
    (g : SmoothRiemannianMetric I M) {f h k : M → ℝ} {μ : Measure M}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hk : AEStronglyMeasurable k μ) (hk0 : ∀ᵐ x ∂μ, 0 ≤ k x)
    (hfi : Integrable (fun x => normGradSqFun g f x * k x) μ)
    (hhi : Integrable (fun x => normGradSqFun g h x * k x) μ) :
    Integrable (fun x => g.inner x (gradFun g f x) (gradFun g h x) * k x) μ ∧
      4 * (∫ x, g.inner x (gradFun g f x) (gradFun g h x) * k x ∂μ) =
        (∫ x, normGradSqFun g (fun y => f y + h y) x * k x ∂μ) -
          ∫ x, normGradSqFun g (fun y => f y - h y) x * k x ∂μ := by
  obtain ⟨hAi, hBi, _, _⟩ := integrable_weighted_gradient_add_sub g hf hh hk hk0 hfi hhi
  have hp (x : M) := four_mul_inner_gradient_eq_normGradSq_add_sub g
    (hf.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp)) (x := x)
  have he (x : M) : (1 / 4 : ℝ) *
      (normGradSqFun g (fun y => f y + h y) x * k x -
        normGradSqFun g (fun y => f y - h y) x * k x) =
      g.inner x (gradFun g f x) (gradFun g h x) * k x := by
    nlinarith only [congrArg (fun z : ℝ => z * k x) (hp x)]
  have hi := ((hAi.sub hBi).const_mul (1 / 4 : ℝ)).congr (Eventually.of_forall he)
  refine ⟨hi, ?_⟩
  rw [← integral_const_mul, ← integral_sub hAi hBi]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by nlinarith only [congrArg (fun z : ℝ => z * k x) (hp x)]
end DifferentialGeometry.Geometry.Operator
