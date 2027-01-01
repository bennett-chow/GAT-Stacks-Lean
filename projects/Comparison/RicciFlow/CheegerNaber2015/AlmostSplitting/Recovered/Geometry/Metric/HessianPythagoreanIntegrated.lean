/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianDistanceIntegrated
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianEndpointMean
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.MinJoinDistanceFTC
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianEndpointDerivative
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.GradientAlongCurve
import DifferentialGeometry.Geometry.Comparison.Distance.Gradient
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.MeanOscillation

/-! Integrated actual Pythagorean discrepancy along minimizing geodesics. -/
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

/-- The change of actual squared distance minus squared scalar separation is
bounded by the integrated connecting-segment Hessian and actual velocity errors,
plus the scalar mean error on the comparison segment itself. The curve may
cross the cut locus or the base point. -/
theorem enorm_pythagorean_discrepancy_increment_le_hessian_and_velocity_error
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (x p q : M)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1,
      MapsTo (minJoin g hEnorm x (minJoin g hEnorm p q t)) (Icc (0 : ℝ) 1) U) :
    let σ := minJoin g hEnorm p q
    let α := f q - f p
    ‖((riemannianEDist I x q).toReal ^ 2 - (f q - f x) ^ 2) -
        ((riemannianEDist I x p).toReal ^ 2 - (f p - f x) ^ 2)‖ₑ ≤
      (2 * ∫⁻ t in Icc (0 : ℝ) 1,
        ENNReal.ofReal |α| * ((riemannianEDist I x (σ t)) ^ 2 * ∫⁻ a in Icc (0 : ℝ) 1,
          ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm x (σ t) a) 2
            (hessTensorAt g f (minJoin g hEnorm x (σ t) a))))) +
        ENNReal.ofReal ((riemannianEDist I x (σ t)).toReal * Real.sqrt (g.inner (σ t)
          (mfderiv 𝓘(ℝ, ℝ) I σ t 1 - α • gradFun g f (σ t))
          (mfderiv 𝓘(ℝ, ℝ) I σ t 1 - α • gradFun g f (σ t))))) +
      ENNReal.ofReal (2 * |α|) * ((riemannianEDist I p q) ^ 2 * ∫⁻ t in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (normSq0S g (σ t) 2 (hessTensorAt g f (σ t))))) := by
  let σ := minJoin g hEnorm p q
  let α := f q - f p
  have hσU : MapsTo σ (Icc (0 : ℝ) 1) U := by
    intro t ht
    simpa only [minJoin_one] using hpath t ht (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  have hfc : ContinuousOn (f ∘ σ) (Icc (0 : ℝ) 1) :=
    hf.continuousOn.comp (minJoin_cont g hEnorm p q).continuousOn hσU
  have hfi : IntervalIntegrable (fun t => f (σ t)) volume 0 1 :=
    hfc.intervalIntegrable_of_Icc zero_le_one
  have hm := enorm_integral_minJoin_sub_endpoint_average_le_hessian g hEnorm
    hU hf p q hσU
  have hb := enorm_distance_sq_increment_sub_scalar_mean_le g hEnorm hU hf x p q hpath α
  have hmean : (∫ t in (0 : ℝ)..1, f (σ t) - f x) =
      (∫ t in (0 : ℝ)..1, f (σ t)) - f x := by
    rw [intervalIntegral.integral_sub hfi intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul]
  have hid : ((riemannianEDist I x q).toReal ^ 2 - (f q - f x) ^ 2) -
      ((riemannianEDist I x p).toReal ^ 2 - (f p - f x) ^ 2) =
      ((riemannianEDist I x q).toReal ^ 2 - (riemannianEDist I x p).toReal ^ 2 -
        2 * α * (∫ t in (0 : ℝ)..1, f (σ t) - f x)) +
      (2 * α) * ((∫ t in (0 : ℝ)..1, f (σ t)) - (f p + f q) / 2) := by
    rw [hmean]
    dsimp only [α]
    ring
  change ‖((riemannianEDist I x q).toReal ^ 2 - (f q - f x) ^ 2) -
    ((riemannianEDist I x p).toReal ^ 2 - (f p - f x) ^ 2)‖ₑ ≤ _
  rw [hid]
  apply (enorm_add_le _ _).trans
  apply add_le_add hb
  rw [enorm_mul, ← ofReal_norm, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul' le_rfl hm
end DifferentialGeometry
