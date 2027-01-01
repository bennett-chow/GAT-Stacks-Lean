/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.MinJoinEndpointGradientVelocityBound
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.MinJoinScaledVelocityContinuity
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.MeasureTheory.SqrtMean

/-! Integrated metric velocity error from actual gradient and endpoint bounds. -/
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

/-- The L1 error between minimizing velocity and the scalar-increment-scaled
gradient is bounded by the square root of its energy estimate. It covers either
orientation, coincident endpoints and negative squared-gradient excess. -/
theorem lintegral_minJoin_endpoint_gradient_velocity_error_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (x y : M)
    (hpath : MapsTo (minJoin g hEnorm x y) (Icc (0 : ℝ) 1) U)
    {ε : ℝ}
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, g.inner (minJoin g hEnorm x y t)
      (gradFun g f (minJoin g hEnorm x y t)) (gradFun g f (minJoin g hEnorm x y t)) ≤ 1 + ε) :
    (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (g.inner (minJoin g hEnorm x y t)
      (mfderiv 𝓘(ℝ, ℝ) I (minJoin g hEnorm x y) t 1 -
        (f y - f x) • gradFun g f (minJoin g hEnorm x y t))
      (mfderiv 𝓘(ℝ, ℝ) I (minJoin g hEnorm x y) t 1 -
        (f y - f x) • gradFun g f (minJoin g hEnorm x y t))))) ≤
      ENNReal.ofReal (Real.sqrt ((riemannianEDist I x y).toReal ^ 2 -
        (f y - f x) ^ 2 + ε * (f y - f x) ^ 2)) := by
  let γ := minJoin g hEnorm x y
  let L := (riemannianEDist I x y).toReal
  let α := f y - f x
  let V := fun t => mfderiv 𝓘(ℝ, ℝ) I γ t 1
  let Q := fun t => g.inner (γ t)
    (V t - α • gradFun g f (γ t)) (V t - α • gradFun g f (γ t))
  let B := L ^ 2 - α ^ 2 + ε * α ^ 2
  let μ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hQ : ContinuousOn Q (Icc (0 : ℝ) 1) :=
    continuousOn_minJoin_scaled_gradient_velocity_energy g hEnorm hU hf x y α hpath
  have hQ0 (t : ℝ) : 0 ≤ Q t := metric_inner_self_nonneg g _ _
  have henergy := integral_minJoin_endpoint_gradient_velocity_error_le g hEnorm hU hf x y hpath
    hgrad
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at henergy
  change (∫ t, Q t ∂μ) ≤ B at henergy
  have hB : 0 ≤ B := (integral_nonneg hQ0).trans henergy
  have hsq : (∫ t, Q t ∂μ) ≤ (Real.sqrt B) ^ 2 := by
    rwa [Real.sq_sqrt hB]
  exact lintegral_sqrt_le_of_integral_le_sq hQ.integrableOn_Icc
    (Eventually.of_forall hQ0) (Real.sqrt_nonneg B) hsq
end DifferentialGeometry
