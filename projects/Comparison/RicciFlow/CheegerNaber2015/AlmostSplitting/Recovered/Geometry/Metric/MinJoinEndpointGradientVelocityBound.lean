/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.MinJoinScaledGradientVelocityEnergy

/-! Geodesic direction control from squared-gradient and endpoint errors. -/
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

/-- Squared-gradient control bounds the actual velocity error at the scale
of the scalar endpoint increment. Both orientations and zero endpoint increment
are included; the estimate does not require the increment to be nonnegative. -/
theorem integral_minJoin_endpoint_gradient_velocity_error_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (x y : M)
    (hpath : MapsTo (minJoin g hEnorm x y) (Icc (0 : ℝ) 1) U)
    {ε : ℝ}
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, g.inner (minJoin g hEnorm x y t)
      (gradFun g f (minJoin g hEnorm x y t)) (gradFun g f (minJoin g hEnorm x y t)) ≤ 1 + ε) :
    (∫ t in (0 : ℝ)..1, g.inner (minJoin g hEnorm x y t)
      (mfderiv 𝓘(ℝ, ℝ) I (minJoin g hEnorm x y) t 1 -
        (f y - f x) • gradFun g f (minJoin g hEnorm x y t))
      (mfderiv 𝓘(ℝ, ℝ) I (minJoin g hEnorm x y) t 1 -
        (f y - f x) • gradFun g f (minJoin g hEnorm x y t))) ≤
      (riemannianEDist I x y).toReal ^ 2 - (f y - f x) ^ 2 + ε * (f y - f x) ^ 2 := by
  rw [integral_minJoin_scaled_gradient_velocity_error_eq g hEnorm hU hf x y (f y - f x) hpath]
  let γ := minJoin g hEnorm x y
  let L := (riemannianEDist I x y).toReal
  let G := fun t => g.inner (γ t) (gradFun g f (γ t)) (gradFun g f (γ t))
  let α := f y - f x
  change L ^ 2 + α ^ 2 * (∫ t in (0 : ℝ)..1, G t) - 2 * α * α ≤
    L ^ 2 - α ^ 2 + ε * α ^ 2
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    intrinsicGeodesic_contMDiff g hEnorm x (minimizingVec g hEnorm x y)
  have hGc : ContinuousOn G (Icc (0 : ℝ) 1) :=
    (contMDiffOn_inner_gradFun g hU hf hf).continuousOn.comp
      hγ.continuous.continuousOn hpath
  have hGmean : (∫ t in (0 : ℝ)..1, G t) ≤ 1 + ε := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hGc.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const hgrad
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hm
  calc
    _ ≤ L ^ 2 + α ^ 2 * (1 + ε) - 2 * α * α :=
      sub_le_sub_right (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hGmean (sq_nonneg α))) _
    _ = _ := by ring
end DifferentialGeometry
