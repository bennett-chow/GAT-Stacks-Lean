/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.HessianDistanceGradientPerturbation
import CheegerColdingNaber.Geometry.Metric.GradientAlongCurve
import DifferentialGeometry.Geometry.Comparison.Distance.Gradient
import CheegerColdingNaber.MeasureTheory.MeanOscillation

/-! Radial distance variation with controlled error in the actual curve velocity. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Geodesic Geometry.Riemannian.Exponential
open Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

/-- At a regular minimizing pair, an arbitrary differentiable curve has radial
first-variation error bounded by the scalar Hessian error and the actual metric
size of its deviation from a scaled gradient. -/
theorem enorm_distance_deriv_sub_scaled_endpoint_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x : M} {σ : ℝ → M} {t : ℝ}
    (hσ : MDifferentiableAt 𝓘(ℝ, ℝ) I σ t)
    (hxy : (x, σ t) ∈ minimizingPairDomain g hEnorm) (hne : x ≠ σ t)
    (hpath : MapsTo (minJoin g hEnorm x (σ t)) (Icc (0 : ℝ) 1) U) (α : ℝ) :
    ‖(riemannianEDist I x (σ t)).toReal *
        deriv (fun s => (riemannianEDist I x (σ s)).toReal) t - α * (f (σ t) - f x)‖ₑ ≤
      ENNReal.ofReal |α| * ((riemannianEDist I x (σ t)) ^ 2 * ∫⁻ a in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm x (σ t) a) 2
          (hessTensorAt g f (minJoin g hEnorm x (σ t) a))))) +
      ENNReal.ofReal ((riemannianEDist I x (σ t)).toReal * Real.sqrt (g.inner (σ t)
        (mfderiv 𝓘(ℝ, ℝ) I σ t 1 - α • gradFun g f (σ t))
        (mfderiv 𝓘(ℝ, ℝ) I σ t 1 - α • gradFun g f (σ t)))) := by
  have hρ := (enorm_distance_gradient_pairing_sub_endpoint_le_hessian
    g hEnorm hU hf hxy hne hpath).1
  have hb := enorm_distance_gradient_pairing_sub_scaled_endpoint_le
    g hEnorm hU hf hxy hne hpath α (mfderiv 𝓘(ℝ, ℝ) I σ t 1)
  let ρ : M → ℝ := fun y => (riemannianEDist I x y).toReal
  have hD := mfderiv_comp t hρ hσ
  have hder : deriv (ρ ∘ σ) t =
      g.inner (σ t) (gradientFun g ρ (σ t)) (mfderiv 𝓘(ℝ, ℝ) I σ t 1) := by
    rw [inner_gradientFun]
    rw [mfderiv_eq_fderiv] at hD
    have hv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ) (ρ (σ t))
      (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ)))) hD
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv] using! hv
  change ‖(riemannianEDist I x (σ t)).toReal * deriv (ρ ∘ σ) t -
    α * (f (σ t) - f x)‖ₑ ≤ _
  rw [hder]
  exact hb
end DifferentialGeometry
