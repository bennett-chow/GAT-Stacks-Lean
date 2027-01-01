/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientSegments
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.MeanOscillation

/-! Local C1 gradient-velocity chain rule and endpoint integral identity.
Source: Chow GSM245, chow-lecture08.tex, gradient and `eq: Hess of fcn u`. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.Exponential
open Geometry.Riemannian.VolumeComparison Tensor0SBundle

section Curves
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual derivative along a curve is the gradient-velocity pairing,
under C1 regularity only at the point in question. -/
theorem deriv_comp_eq_inner_grad_velocity_of_contMDiffAt
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {γ : ℝ → M} {t : ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f (γ t))
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t) :
    deriv (f ∘ γ) t = g.inner (γ t) (gradFun g f (γ t))
      (mfderiv 𝓘(ℝ, ℝ) I γ t 1) := by
  have hD := mfderiv_comp t (hf.mdifferentiableAt one_ne_zero)
    (hγ.mdifferentiableAt one_ne_zero)
  have hder : deriv (f ∘ γ) t =
      (mfderiv I 𝓘(ℝ, ℝ) f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) : ℝ) := by
    rw [mfderiv_eq_fderiv] at hD
    have hv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (γ t))
      (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ)))) hD
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv] using! hv
  rw [inner_gradFun]
  exact hder

/-- The integral of the actual gradient-velocity pairing gives endpoint variation.
The function need only be C1 near the image of the compact interval. -/
theorem integral_inner_grad_velocity_eq_sub
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {γ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hf : ∀ t ∈ Icc a b, ContMDiffAt I 𝓘(ℝ, ℝ) 1 f (γ t)) :
    (∫ t in a..b, g.inner (γ t) (gradFun g f (γ t))
      (mfderiv 𝓘(ℝ, ℝ) I γ t 1)) = f (γ b) - f (γ a) := by
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (f ∘ γ) (Icc a b) := by
    intro t ht
    exact ((hf t ht).comp t hγ.contMDiffAt).contMDiffWithinAt
  have hC : ContDiffOn ℝ 1 (f ∘ γ) (Icc a b) := contMDiffOn_iff_contDiffOn.mp hcomp
  have hFTC := intervalIntegral.integral_deriv_of_contDiffOn_Icc hC hab
  change (∫ t in a..b, deriv (f ∘ γ) t) = f (γ b) - f (γ a) at hFTC
  rw [← hFTC]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
  exact (deriv_comp_eq_inner_grad_velocity_of_contMDiffAt g (hf t ht')
    hγ.contMDiffAt).symm
end Curves
end DifferentialGeometry
