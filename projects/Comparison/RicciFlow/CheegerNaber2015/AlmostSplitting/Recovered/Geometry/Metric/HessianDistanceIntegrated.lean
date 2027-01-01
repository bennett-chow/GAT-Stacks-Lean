/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianDistanceAlmostEverywhere
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.MinJoinDistanceFTC
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianEndpointDerivative
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.GradientAlongCurve
import DifferentialGeometry.Geometry.Comparison.Distance.Gradient
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.MeanOscillation

/-! Integrated squared-distance comparison along actual minimizing geodesics. -/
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

/-- The actual squared-distance increment is compared to the scalar mean
along a minimizing geodesic by integrating the Hessian and velocity errors.
The distance path may meet cut points and the base point. -/
theorem enorm_distance_sq_increment_sub_scalar_mean_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (x p q : M)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1,
      MapsTo (minJoin g hEnorm x (minJoin g hEnorm p q t)) (Icc (0 : ℝ) 1) U)
    (α : ℝ) :
    let σ := minJoin g hEnorm p q
    ‖(riemannianEDist I x q).toReal ^ 2 - (riemannianEDist I x p).toReal ^ 2 -
        2 * α * (∫ t in (0 : ℝ)..1, f (σ t) - f x)‖ₑ ≤
      2 * ∫⁻ t in Icc (0 : ℝ) 1,
        ENNReal.ofReal |α| * ((riemannianEDist I x (σ t)) ^ 2 * ∫⁻ a in Icc (0 : ℝ) 1,
          ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm x (σ t) a) 2
            (hessTensorAt g f (minJoin g hEnorm x (σ t) a))))) +
        ENNReal.ofReal ((riemannianEDist I x (σ t)).toReal * Real.sqrt (g.inner (σ t)
          (mfderiv 𝓘(ℝ, ℝ) I σ t 1 - α • gradFun g f (σ t))
          (mfderiv 𝓘(ℝ, ℝ) I σ t 1 - α • gradFun g f (σ t)))) := by
  let σ := minJoin g hEnorm p q
  let ρ := fun t => (riemannianEDist I x (σ t)).toReal
  let Δ := fun t => f (σ t) - f x
  let Q := fun t => ρ t * deriv ρ t - α * Δ t
  have hσ : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ :=
    intrinsicGeodesic_contMDiff g hEnorm p (minimizingVec g hEnorm p q)
  have hσU : MapsTo σ (Icc (0 : ℝ) 1) U := by
    intro t ht
    simpa only [minJoin_one] using hpath t ht (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  have hΔc : ContinuousOn Δ (Icc (0 : ℝ) 1) :=
    (hf.continuousOn.comp hσ.continuous.continuousOn hσU).sub continuousOn_const
  have hΔi : IntervalIntegrable Δ volume 0 1 := hΔc.intervalIntegrable_of_Icc zero_le_one
  have hL := (LipschitzWith.dist_right x).comp (lipschitzWith_minJoin g hEnorm p q)
  have hr : ρ = (fun t => dist x (σ t)) := by
    funext t
    rw [show ρ t = (riemannianEDist I x (σ t)).toReal from rfl,
      ← IsRiemannianManifold.out (I := I), edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hA : AbsolutelyContinuousOnInterval ρ 0 1 := by
    rw [hr]
    exact hL.lipschitzOnWith.absolutelyContinuousOnInterval
  have hρi : IntervalIntegrable (fun t => ρ t * deriv ρ t) volume 0 1 :=
    hA.intervalIntegrable_deriv.continuousOn_mul hA.continuousOn
  have hparts := hA.integral_mul_deriv_eq_deriv_mul hA
  have hcomm : (∫ t in (0 : ℝ)..1, deriv ρ t * ρ t) =
      ∫ t in (0 : ℝ)..1, ρ t * deriv ρ t := by
    apply intervalIntegral.integral_congr
    intro t _
    exact mul_comm _ _
  rw [hcomm] at hparts
  have hprod : 2 * (∫ t in (0 : ℝ)..1, ρ t * deriv ρ t) = ρ 1 ^ 2 - ρ 0 ^ 2 := by
    rw [pow_two, pow_two]
    linarith
  have hprod' : 2 * (∫ t in (0 : ℝ)..1, ρ t * deriv ρ t) =
      (riemannianEDist I x q).toReal ^ 2 - (riemannianEDist I x p).toReal ^ 2 := by
    simpa only [ρ, σ, minJoin_one, minJoin_zero] using hprod
  have hQi : (∫ t in (0 : ℝ)..1, Q t) =
      (∫ t in (0 : ℝ)..1, ρ t * deriv ρ t) - α * ∫ t in (0 : ℝ)..1, Δ t := by
    dsimp only [Q]
    rw [intervalIntegral.integral_sub hρi (hΔi.const_mul α), intervalIntegral.integral_const_mul]
  have hid : (riemannianEDist I x q).toReal ^ 2 - (riemannianEDist I x p).toReal ^ 2 -
      2 * α * (∫ t in (0 : ℝ)..1, Δ t) = 2 * ∫ t in (0 : ℝ)..1, Q t := by
    rw [hQi, ← hprod']
    ring
  change ‖(riemannianEDist I x q).toReal ^ 2 - (riemannianEDist I x p).toReal ^ 2 -
    2 * α * (∫ t in (0 : ℝ)..1, Δ t)‖ₑ ≤ _
  rw [hid, enorm_mul]
  have htwo : ‖(2 : ℝ)‖ₑ = 2 := Real.enorm_natCast 2
  rw [htwo]
  apply mul_le_mul' le_rfl
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  apply (enorm_integral_le_lintegral_enorm Q).trans
  exact lintegral_mono_ae
    (ae_enorm_distance_minJoin_deriv_sub_scaled_endpoint_le g hEnorm hU hf x p q hpath α)
end DifferentialGeometry
