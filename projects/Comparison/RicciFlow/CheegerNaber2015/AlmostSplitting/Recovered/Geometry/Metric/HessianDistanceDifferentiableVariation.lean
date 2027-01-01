/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.MinJoinDistanceFirstVariation
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianEndpointDerivative
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.GradientAlongCurve
import DifferentialGeometry.Geometry.Comparison.Distance.Gradient
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.MeanOscillation

/-! Hessian distance variation at scalar differentiability points, including cut points. -/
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

/-- The scaled-gradient comparison error at any differentiability point of
actual distance along a C1 curve is bounded by the actual Hessian integral and
actual velocity error. The diagonal is included, and no regular-pair or ambient
smoothness hypothesis is used. -/
theorem enorm_distance_deriv_sub_scaled_endpoint_le_of_differentiable
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x : M} {σ : ℝ → M} {t : ℝ}
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 σ t)
    (hd : DifferentiableAt ℝ (fun s => (riemannianEDist I x (σ s)).toReal) t)
    (hpath : MapsTo (minJoin g hEnorm x (σ t)) (Icc (0 : ℝ) 1) U) (α : ℝ) :
    ‖(riemannianEDist I x (σ t)).toReal *
        deriv (fun s => (riemannianEDist I x (σ s)).toReal) t - α * (f (σ t) - f x)‖ₑ ≤
      ENNReal.ofReal |α| * ((riemannianEDist I x (σ t)) ^ 2 * ∫⁻ a in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm x (σ t) a) 2
          (hessTensorAt g f (minJoin g hEnorm x (σ t) a))))) +
      ENNReal.ofReal ((riemannianEDist I x (σ t)).toReal * Real.sqrt (g.inner (σ t)
        (mfderiv 𝓘(ℝ, ℝ) I σ t 1 - α • gradFun g f (σ t))
        (mfderiv 𝓘(ℝ, ℝ) I σ t 1 - α • gradFun g f (σ t)))) := by
  by_cases hsame : x = σ t
  · have hz : (riemannianEDist I x (σ t)).toReal = 0 := by
      rw [hsame, riemannianEDist_self, ENNReal.toReal_zero]
    have hfz : f (σ t) - f x = 0 := by rw [hsame, sub_self]
    rw [hz, hfz, zero_mul, mul_zero, sub_self, enorm_zero]
    exact bot_le
  have hne : x ≠ σ t := hsame
  let γ := minJoin g hEnorm x (σ t)
  let D := (riemannianEDist I x (σ t)).toReal
  let W : TangentSpace I (σ t) := mfderiv 𝓘(ℝ, ℝ) I γ 1 1
  let V := mfderiv 𝓘(ℝ, ℝ) I σ t 1
  let F := gradFun g f (σ t)
  have hγone : γ 1 = σ t := minJoin_one g hEnorm x (σ t)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    intrinsicGeodesic_contMDiff g hEnorm x (minimizingVec g hEnorm x (σ t))
  have hpoint : γ 1 ∈ U := hpath (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  have hc := deriv_comp_eq_inner_grad_velocity_of_contMDiffAt g
    ((hf.contMDiffAt (hU.mem_nhds hpoint)).of_le (by simp))
    ((hγ.of_le (by simp)).contMDiffAt (x := 1))
  rw [hγone] at hc
  change deriv (f ∘ γ) 1 = g.inner (σ t) F W at hc
  have hb := enorm_deriv_minJoin_sub_endpoint_difference_le_hessian g hEnorm
    hU hf x (σ t) hpath (t := 1) (by simp)
  change ‖deriv (f ∘ γ) 1 - (f (σ t) - f x)‖ₑ ≤ _ at hb
  rw [hc, g.symm (σ t) F W] at hb
  have hs : g.inner (σ t) W W = D ^ 2 := by
    have hspeed := intrinsicGeodesic_speedSq_eq g hEnorm x (minimizingVec g hEnorm x (σ t)) 1
    have hsq := congrArg (fun q : ℝ => q ^ 2) (minimizingVec_len g hEnorm x (σ t))
    rw [Real.sq_sqrt (metric_inner_self_nonneg g _ _)] at hsq
    have hresult := hspeed.trans hsq
    change g.inner (γ 1) (mfderiv 𝓘(ℝ, ℝ) I γ 1 1)
      (mfderiv 𝓘(ℝ, ℝ) I γ 1 1) = D ^ 2 at hresult
    change g.inner (γ 1) W W = D ^ 2 at hresult
    rwa [hγone] at hresult
  have hfirst := distance_mul_deriv_comp_eq_inner_minJoin_velocity g hEnorm x hσ hne hd
  rw [hfirst]
  change ‖g.inner (σ t) W V - α * (f (σ t) - f x)‖ₑ ≤ _
  have hid : g.inner (σ t) W V - α * (f (σ t) - f x) =
      α * (g.inner (σ t) W F - (f (σ t) - f x)) + g.inner (σ t) W (V - α • F) := by
    simp only [map_sub, map_smul, smul_eq_mul]
    ring
  rw [hid]
  apply (enorm_add_le _ _).trans
  apply add_le_add
  · rw [enorm_mul, ← ofReal_norm, Real.norm_eq_abs]
    exact mul_le_mul' le_rfl hb
  · rw [← ofReal_norm, Real.norm_eq_abs]
    apply ENNReal.ofReal_le_ofReal
    have hcs := abs_inner_le_sqrt_mul_sqrt g (σ t) W (V - α • F)
    rw [hs, Real.sqrt_sq (show 0 ≤ D from ENNReal.toReal_nonneg)] at hcs
    exact hcs
end DifferentialGeometry
