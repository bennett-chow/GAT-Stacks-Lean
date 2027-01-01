/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianAffineSegment
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.MeanOscillation

/-! Hessian control of the actual scalar mean versus its endpoint average. -/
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

/-- The mean of a smooth scalar function along the actual minimizing segment
differs from the average of its endpoint values by at most the squared-distance
Hessian integral. Coincident endpoints are allowed. -/
theorem enorm_integral_minJoin_sub_endpoint_average_le_hessian
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (x y : M)
    (hpath : MapsTo (minJoin g hEnorm x y) (Icc (0 : ℝ) 1) U) :
    ‖(∫ t in (0 : ℝ)..1, f (minJoin g hEnorm x y t)) - (f x + f y) / 2‖ₑ ≤
      (riemannianEDist I x y) ^ 2 * ∫⁻ a in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm x y a) 2
          (hessTensorAt g f (minJoin g hEnorm x y a)))) := by
  let γ := minJoin g hEnorm x y
  let ℓ := fun t : ℝ => (1 - t) * f x + t * f y
  let μ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hfc : ContinuousOn (f ∘ γ) (Icc (0 : ℝ) 1) :=
    hf.continuousOn.comp (minJoin_cont g hEnorm x y).continuousOn hpath
  have hℓc : Continuous ℓ :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hℓ : (∫ t, ℓ t ∂μ) = (f x + f y) / 2 := by
    rw [show (∫ t, ℓ t ∂μ) = ∫ t in (0 : ℝ)..1, ℓ t by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]]
    have hform : ℓ = fun t => f x + t * (f y - f x) := by funext t; dsimp [ℓ]; ring
    have hlin : IntervalIntegrable (fun t : ℝ => t * (f y - f x)) volume 0 1 :=
      (continuous_id.mul continuous_const).intervalIntegrable 0 1
    rw [hform, intervalIntegral.integral_add intervalIntegrable_const hlin,
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const, _root_.integral_id]
    norm_num
    ring
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  change ‖(∫ t, f (γ t) ∂μ) - (f x + f y) / 2‖ₑ ≤ _
  have hfi : Integrable (fun t => f (γ t)) μ := hfc.integrableOn_Icc
  have hℓi : Integrable ℓ μ := hℓc.continuousOn.integrableOn_Icc
  rw [← hℓ, ← integral_sub hfi hℓi]
  apply (enorm_integral_le_lintegral_enorm _).trans
  calc
    _ ≤ ∫⁻ _t, ((riemannianEDist I x y) ^ 2 * ∫⁻ a in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (normSq0S g (γ a) 2 (hessTensorAt g f (γ a))))) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact enorm_minJoin_sub_affine_endpoints_le_hessian g hEnorm hU hf x y hpath ht
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]
end DifferentialGeometry
