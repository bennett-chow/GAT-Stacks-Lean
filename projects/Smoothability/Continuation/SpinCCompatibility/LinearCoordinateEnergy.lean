import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Coordinate energy under a fixed fiber map with an isometric target inclusion -/

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Smoothability.SpinSpinCCompatibility

variable {E F G W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Differentiating an actual coordinate equality retains both literal fixed linear maps. -/
theorem fderiv_coordinate_embedding (e : F →ₗᵢ[ℝ] W) (U : G →L[ℝ] W)
    {f : E → G} {g : E → F} (h : ∀ y, e (g y) = U (f y))
    {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    e.toContinuousLinearMap.comp (fderiv ℝ g x) = U.comp (fderiv ℝ f x) := by
  have h1 := e.toContinuousLinearMap.hasFDerivAt.comp x hg.hasFDerivAt
  have h2 := U.hasFDerivAt.comp x hf.hasFDerivAt
  have he : (e.toContinuousLinearMap ∘ g) = (U ∘ f) := funext h
  rw [he] at h1
  exact h1.unique h2

/-- No equality between the two fiber norms is required: the fixed map supplies its norm. -/
theorem coordinate_embedding_energy_le (e : F →ₗᵢ[ℝ] W) (U : G →L[ℝ] W)
    {f : E → G} {g : E → F} (h : ∀ y, e (g y) = U (f y))
    {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ‖g x‖ ^ 2 + ‖fderiv ℝ g x‖ ^ 2 ≤
      ‖U‖ ^ 2 * (‖f x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2) := by
  have hv : ‖g x‖ ≤ ‖U‖ * ‖f x‖ := by
    rw [← e.norm_map, h]
    exact U.le_opNorm _
  have hd := fderiv_coordinate_embedding e U h hf hg
  have hdn : ‖fderiv ℝ g x‖ ≤ ‖U‖ * ‖fderiv ℝ f x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro v
    rw [← e.norm_map]
    change ‖(e.toContinuousLinearMap.comp (fderiv ℝ g x)) v‖ ≤ _
    rw [hd]
    calc
      _ ≤ ‖U‖ * ‖fderiv ℝ f x v‖ := U.le_opNorm _
      _ ≤ ‖U‖ * (‖fderiv ℝ f x‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((fderiv ℝ f x).le_opNorm v) (norm_nonneg _)
      _ = _ := by ring
  have hv2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hv
  have hd2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hdn
  nlinarith

/-- The same fixed fiber estimate integrates against the same actual chart measure. -/
theorem integral_coordinate_embedding_energy_le [MeasurableSpace E] {μ : Measure E}
    (e : F →ₗᵢ[ℝ] W) (U : G →L[ℝ] W)
    {f : E → G} {g : E → F} (h : ∀ y, e (g y) = U (f y))
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hfv : MemLp f 2 μ) (hfd : MemLp (fderiv ℝ f) 2 μ)
    (hgv : MemLp g 2 μ) (hgd : MemLp (fderiv ℝ g) 2 μ) :
    (∫ y, ‖g y‖ ^ 2 + ‖fderiv ℝ g y‖ ^ 2 ∂μ) ≤
      ‖U‖ ^ 2 * ∫ y, ‖f y‖ ^ 2 + ‖fderiv ℝ f y‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono
    ((hgv.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).add
      (hgd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)))
    (((hfv.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).add
      (hfd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))).const_mul _)
  exact fun y => coordinate_embedding_energy_le e U h (hf y) (hg y)

end Smoothability.SpinSpinCCompatibility
