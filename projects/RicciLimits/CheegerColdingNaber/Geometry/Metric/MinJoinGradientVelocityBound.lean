/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.MinJoinGradientVelocityEnergy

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

/-- A squared-gradient bound and nearly maximal scalar endpoint separation
control the integrated squared difference between actual minimizing velocity
and the length-scaled gradient. Here ε bounds squared gradient excess, not
unsquared gradient excess. No sign assumptions on ε or δ are needed. -/
theorem integral_minJoin_gradient_velocity_error_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (x y : M)
    (hpath : MapsTo (minJoin g hEnorm x y) (Icc (0 : ℝ) 1) U)
    {ε δ : ℝ}
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, g.inner (minJoin g hEnorm x y t)
      (gradFun g f (minJoin g hEnorm x y t)) (gradFun g f (minJoin g hEnorm x y t)) ≤ 1 + ε)
    (hend : (riemannianEDist I x y).toReal - δ ≤ f y - f x) :
    (∫ t in (0 : ℝ)..1, g.inner (minJoin g hEnorm x y t)
      (mfderiv 𝓘(ℝ, ℝ) I (minJoin g hEnorm x y) t 1 -
        (riemannianEDist I x y).toReal • gradFun g f (minJoin g hEnorm x y t))
      (mfderiv 𝓘(ℝ, ℝ) I (minJoin g hEnorm x y) t 1 -
        (riemannianEDist I x y).toReal • gradFun g f (minJoin g hEnorm x y t))) ≤
      (riemannianEDist I x y).toReal ^ 2 * ε +
        2 * (riemannianEDist I x y).toReal * δ := by
  rw [integral_minJoin_gradient_velocity_error_eq g hEnorm hU hf x y hpath]
  let γ := minJoin g hEnorm x y
  let L := (riemannianEDist I x y).toReal
  let G := fun t => g.inner (γ t) (gradFun g f (γ t)) (gradFun g f (γ t))
  change L ^ 2 * (1 + ∫ t in (0 : ℝ)..1, G t) - 2 * L * (f y - f x) ≤
    L ^ 2 * ε + 2 * L * δ
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    intrinsicGeodesic_contMDiff g hEnorm x (minimizingVec g hEnorm x y)
  have hGc : ContinuousOn G (Icc (0 : ℝ) 1) :=
    (contMDiffOn_inner_gradFun g hU hf hf).continuousOn.comp
      hγ.continuous.continuousOn hpath
  have hGmean : (∫ t in (0 : ℝ)..1, G t) ≤ 1 + ε := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hGc.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const hgrad
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hm
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  calc
    _ ≤ L ^ 2 * (1 + (1 + ε)) - 2 * L * (L - δ) :=
      sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add le_rfl hGmean) (sq_nonneg L))
        (mul_le_mul_of_nonneg_left hend (mul_nonneg zero_le_two hL))
    _ = _ := by ring
end DifferentialGeometry
