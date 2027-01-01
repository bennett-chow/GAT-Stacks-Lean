/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.MinJoinGradientVelocityBound
import CheegerColdingNaber.MeasureTheory.SqrtMean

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

/-- The integral of the actual metric velocity error is bounded by the square
root of its energy estimate. Endpoint distance zero is included, and no signs
are imposed on the squared-gradient or endpoint errors. -/
theorem lintegral_minJoin_gradient_velocity_error_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (x y : M)
    (hpath : MapsTo (minJoin g hEnorm x y) (Icc (0 : ℝ) 1) U)
    {ε δ : ℝ}
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, g.inner (minJoin g hEnorm x y t)
      (gradFun g f (minJoin g hEnorm x y t)) (gradFun g f (minJoin g hEnorm x y t)) ≤ 1 + ε)
    (hend : (riemannianEDist I x y).toReal - δ ≤ f y - f x) :
    (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (g.inner (minJoin g hEnorm x y t)
      (mfderiv 𝓘(ℝ, ℝ) I (minJoin g hEnorm x y) t 1 -
        (riemannianEDist I x y).toReal • gradFun g f (minJoin g hEnorm x y t))
      (mfderiv 𝓘(ℝ, ℝ) I (minJoin g hEnorm x y) t 1 -
        (riemannianEDist I x y).toReal • gradFun g f (minJoin g hEnorm x y t))))) ≤
      ENNReal.ofReal (Real.sqrt ((riemannianEDist I x y).toReal ^ 2 * ε +
        2 * (riemannianEDist I x y).toReal * δ)) := by
  let γ := minJoin g hEnorm x y
  let L := (riemannianEDist I x y).toReal
  let V := fun t => mfderiv 𝓘(ℝ, ℝ) I γ t 1
  let G := fun t => g.inner (γ t) (gradFun g f (γ t)) (gradFun g f (γ t))
  let Q := fun t => g.inner (γ t)
    (V t - L • gradFun g f (γ t)) (V t - L • gradFun g f (γ t))
  let B := L ^ 2 * ε + 2 * L * δ
  let μ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    intrinsicGeodesic_contMDiff g hEnorm x (minimizingVec g hEnorm x y)
  have hpre : IsOpen (γ ⁻¹' U) := hU.preimage hγ.continuous
  have hcomp : ContDiffOn ℝ ∞ (f ∘ γ) (γ ⁻¹' U) :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp hγ.contMDiffOn (fun _ ht => ht))
  have hD : ContDiffOn ℝ 1 (deriv (f ∘ γ)) (Icc (0 : ℝ) 1) :=
    (hcomp.deriv_of_isOpen hpre (by simp)).mono hpath
  have hG : ContinuousOn G (Icc (0 : ℝ) 1) :=
    (contMDiffOn_inner_gradFun g hU hf hf).continuousOn.comp
      hγ.continuous.continuousOn hpath
  have hid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Q t = L ^ 2 + L ^ 2 * G t - 2 * L * deriv (f ∘ γ) t := by
    have hs : g.inner (γ t) (V t) (V t) = L ^ 2 := by
      have hspeed := intrinsicGeodesic_speedSq_eq g hEnorm x (minimizingVec g hEnorm x y) t
      have hsq := congrArg (fun q : ℝ => q ^ 2) (minimizingVec_len g hEnorm x y)
      rw [Real.sq_sqrt (metric_inner_self_nonneg g _ _)] at hsq
      simpa only [γ, V, minJoin, L] using! hspeed.trans hsq
    have hder := deriv_comp_eq_inner_grad_velocity_of_contMDiffAt g
      ((hf.contMDiffAt (hU.mem_nhds (hpath ht))).of_le (by simp))
      (hγ.of_le (by simp)).contMDiffAt
    change deriv (f ∘ γ) t = g.inner (γ t) (gradFun g f (γ t)) (V t) at hder
    have hsym := g.symm (γ t) (V t) (gradFun g f (γ t))
    dsimp only [Q, G]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [hs, hsym, ← hder]
    ring
  have hpoly : ContinuousOn (fun t => L ^ 2 + L ^ 2 * G t -
      2 * L * deriv (f ∘ γ) t) (Icc (0 : ℝ) 1) :=
    (continuousOn_const.add (continuousOn_const.mul hG)).sub
      (continuousOn_const.mul hD.continuousOn)
  have hQ : ContinuousOn Q (Icc (0 : ℝ) 1) := hpoly.congr hid
  have hQ0 (t : ℝ) : 0 ≤ Q t := metric_inner_self_nonneg g _ _
  have henergy := integral_minJoin_gradient_velocity_error_le g hEnorm hU hf x y hpath
    hgrad hend
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at henergy
  change (∫ t, Q t ∂μ) ≤ B at henergy
  have hB : 0 ≤ B := (integral_nonneg hQ0).trans henergy
  have hsq : (∫ t, Q t ∂μ) ≤ (Real.sqrt B) ^ 2 := by
    rwa [Real.sq_sqrt hB]
  exact lintegral_sqrt_le_of_integral_le_sq hQ.integrableOn_Icc
    (Eventually.of_forall hQ0) (Real.sqrt_nonneg B) hsq
end DifferentialGeometry
