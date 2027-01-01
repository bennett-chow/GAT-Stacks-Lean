/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the two moment estimates in the regular measure normalization.
-/
import ScalarPole
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff ENNReal
namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The local energy is bounded by the derivative of the compactly supported
test function. No derivative of the regularization occurs in the bound. -/
theorem pole_integral (v : E) {f η : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) (hp : ∀ z, 0 ≤ η z) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε →
      let D := fun z => η z * (fderiv ℝ f z v) ^ 2 * deriv (polePrimitive ε) (f z)
      Integrable D μ ∧ ∀ s : Set E, ∫ z in s, D z ∂μ ≤ C := by
  let Y := fun z => fderiv ℝ f z v
  let A := fun z => η z * Y z
  have hy : ContDiff ℝ ∞ Y :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hA : ContDiff ℝ ∞ A := he.mul hy
  have sA : HasCompactSupport A := hs.mul_right
  let B := fun z => fderiv ℝ A z v
  have cB : Continuous B :=
    (hA.continuous_fderiv (by simp)).clm_apply continuous_const
  have sB : HasCompactSupport B := sA.fderiv_apply ℝ v
  let W := fun z => ‖B z‖ * (1 + |f z|)
  have iW : Integrable W μ :=
    (cB.norm.mul (continuous_const.add hf.continuous.abs)).integrable_of_hasCompactSupport
      sB.norm.mul_right
  refine ⟨∫ z, W z ∂μ, fun ε hε => ?_⟩
  intro D
  let G := polePrimitive ε ∘ f
  have cg : ContDiff ℝ ∞ (polePrimitive ε) := by
    exact contDiff_id.mul (((contDiff_id.pow 2).add contDiff_const).rpow_const_of_ne
      fun z => (add_pos_of_nonneg_of_pos (sq_nonneg z) hε).ne')
  have hG : ContDiff ℝ ∞ G := cg.comp hf
  have i₁ : Integrable (fun z => B z * G z) μ :=
    (cB.mul hG.continuous).integrable_of_hasCompactSupport sB.mul_right
  have i₂ : Integrable (fun z => A z * fderiv ℝ G z v) μ :=
    (hA.continuous.mul ((hG.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport sA.mul_right
  have i₃ : Integrable (fun z => A z * G z) μ :=
    (hA.continuous.mul hG.continuous).integrable_of_hasCompactSupport sA.mul_right
  have eq : D = fun z => A z * fderiv ℝ G z v := by
    funext z
    dsimp only [D, A, Y, G]
    rw [fderiv_comp z (pole_primitive hε (f z)).1 (hf.differentiable (by simp) z),
      ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, smul_eq_mul]
    ring
  have pos : 0 ≤ᵐ[μ] D := ae_of_all _ fun z => by
    have h := (pole_primitive hε (f z)).2.2
    have hn := Real.rpow_nonneg (add_nonneg (sq_nonneg (f z)) hε.le) (-(1 : ℝ) / 4)
    exact mul_nonneg (mul_nonneg (hp z) (sq_nonneg _)) (by linarith only [hn, h])
  have iD : Integrable D μ := eq.symm ▸ i₂
  refine ⟨iD, fun s => (setIntegral_le_integral iD pos).trans ?_⟩
  rw [eq, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := A) (g := G)
    i₁ i₂ i₃ (fun z _ => hA.differentiable (by simp) z)
    (fun z _ => hG.differentiable (by simp) z), ← integral_neg]
  apply integral_mono i₁.neg iW
  intro z
  refine (neg_le_abs (B z * G z)).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (pole_primitive hε (f z)).2.1 (abs_nonneg _)

end MMPCheck
end
