/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianDistanceDifferentiableVariation
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.MinJoinDistanceFTC
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianEndpointDerivative
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.GradientAlongCurve
import DifferentialGeometry.Geometry.Comparison.Distance.Gradient
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.MeanOscillation

/-! Almost-everywhere distance comparison along actual minimizing geodesics. -/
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
  [MetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

/-- Along the actual comparison geodesic, the Hessian and velocity bound
holds almost everywhere, including paths that meet the cut locus or base point.
All connecting segments must lie in the open smoothness domain of f. -/
theorem ae_enorm_distance_minJoin_deriv_sub_scaled_endpoint_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (x p q : M)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1,
      MapsTo (minJoin g hEnorm x (minJoin g hEnorm p q t)) (Icc (0 : ℝ) 1) U)
    (α : ℝ) :
    let σ := minJoin g hEnorm p q
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)),
      ‖(riemannianEDist I x (σ t)).toReal *
          deriv (fun s => (riemannianEDist I x (σ s)).toReal) t - α * (f (σ t) - f x)‖ₑ ≤
        ENNReal.ofReal |α| * ((riemannianEDist I x (σ t)) ^ 2 * ∫⁻ a in Icc (0 : ℝ) 1,
          ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm x (σ t) a) 2
            (hessTensorAt g f (minJoin g hEnorm x (σ t) a))))) +
        ENNReal.ofReal ((riemannianEDist I x (σ t)).toReal * Real.sqrt (g.inner (σ t)
          (mfderiv 𝓘(ℝ, ℝ) I σ t 1 - α • gradFun g f (σ t))
          (mfderiv 𝓘(ℝ, ℝ) I σ t 1 - α • gradFun g f (σ t)))) := by
  let σ := minJoin g hEnorm p q
  have hσ : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ :=
    intrinsicGeodesic_contMDiff g hEnorm p (minimizingVec g hEnorm p q)
  have hL := (LipschitzWith.dist_right x).comp (lipschitzWith_minJoin g hEnorm p q)
  have hA : AbsolutelyContinuousOnInterval (fun s => dist x (σ s)) 0 1 :=
    hL.lipschitzOnWith.absolutelyContinuousOnInterval
  have hr : (fun s => (riemannianEDist I x (σ s)).toReal) = (fun s => dist x (σ s)) := by
    funext s
    rw [← IsRiemannianManifold.out (I := I), edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  filter_upwards [ae_restrict_of_ae hA.ae_differentiableAt,
    ae_restrict_mem measurableSet_Icc] with t ht hmem
  have hd : DifferentiableAt ℝ (fun s => (riemannianEDist I x (σ s)).toReal) t := by
    rw [hr]
    exact ht (by simpa only [uIcc_of_le zero_le_one] using hmem)
  exact enorm_distance_deriv_sub_scaled_endpoint_le_of_differentiable g hEnorm
    hU hf (hσ.of_le (by simp)).contMDiffAt hd (hpath t hmem) α
end DifferentialGeometry
