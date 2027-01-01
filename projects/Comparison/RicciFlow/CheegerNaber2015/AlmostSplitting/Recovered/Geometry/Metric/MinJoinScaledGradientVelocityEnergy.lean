/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.GradientAlongCurve

/-! Actual minimizing-segment velocity error from scalar endpoint increments. -/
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

/-- The exact integrated squared error between canonical minimizing velocity
and an arbitrarily scaled scalar gradient. This identifies the geometric direction
error from actual gradient energy and scalar endpoint separation, without
assuming a gradient flow or product approximation. The scale may be negative. -/
theorem integral_minJoin_scaled_gradient_velocity_error_eq
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (x y : M) (α : ℝ)
    (hpath : MapsTo (minJoin g hEnorm x y) (Icc (0 : ℝ) 1) U) :
    (∫ t in (0 : ℝ)..1, g.inner (minJoin g hEnorm x y t)
      (mfderiv 𝓘(ℝ, ℝ) I (minJoin g hEnorm x y) t 1 -
        α • gradFun g f (minJoin g hEnorm x y t))
      (mfderiv 𝓘(ℝ, ℝ) I (minJoin g hEnorm x y) t 1 -
        α • gradFun g f (minJoin g hEnorm x y t))) =
      (riemannianEDist I x y).toReal ^ 2 + α ^ 2 *
        (∫ t in (0 : ℝ)..1, g.inner (minJoin g hEnorm x y t)
          (gradFun g f (minJoin g hEnorm x y t)) (gradFun g f (minJoin g hEnorm x y t))) -
      2 * α * (f y - f x) := by
  let γ := minJoin g hEnorm x y
  let L := (riemannianEDist I x y).toReal
  let V := fun t => mfderiv 𝓘(ℝ, ℝ) I γ t 1
  let G := fun t => g.inner (γ t) (gradFun g f (γ t)) (gradFun g f (γ t))
  change (∫ t in (0 : ℝ)..1, g.inner (γ t)
    (V t - α • gradFun g f (γ t)) (V t - α • gradFun g f (γ t))) =
    L ^ 2 + α ^ 2 * (∫ t in (0 : ℝ)..1, G t) - 2 * α * (f y - f x)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    intrinsicGeodesic_contMDiff g hEnorm x (minimizingVec g hEnorm x y)
  have hpre : IsOpen (γ ⁻¹' U) := hU.preimage hγ.continuous
  have hcomp : ContDiffOn ℝ ∞ (f ∘ γ) (γ ⁻¹' U) :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp hγ.contMDiffOn (fun _ ht => ht))
  have hD : ContDiffOn ℝ 1 (deriv (f ∘ γ)) (Icc (0 : ℝ) 1) :=
    (hcomp.deriv_of_isOpen hpre (by simp)).mono hpath
  have hDint : IntervalIntegrable (deriv (f ∘ γ)) volume 0 1 :=
    hD.continuousOn.intervalIntegrable_of_Icc zero_le_one
  have hGcont : ContinuousOn G (Icc (0 : ℝ) 1) :=
    (contMDiffOn_inner_gradFun g hU hf hf).continuousOn.comp
      hγ.continuous.continuousOn hpath
  have hGint : IntervalIntegrable G volume 0 1 := hGcont.intervalIntegrable_of_Icc zero_le_one
  have hFTC : (∫ t in (0 : ℝ)..1, deriv (f ∘ γ) t) = f y - f x := by
    simpa only [Function.comp_apply, γ, minJoin_one, minJoin_zero] using
      intervalIntegral.integral_deriv_of_contDiffOn_Icc
        ((hcomp.mono hpath).of_le (by simp)) zero_le_one
  have hid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g.inner (γ t) (V t - α • gradFun g f (γ t)) (V t - α • gradFun g f (γ t)) =
        L ^ 2 + α ^ 2 * G t - 2 * α * deriv (f ∘ γ) t := by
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
    dsimp only [G]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [hs, hsym, ← hder]
    ring
  have hC : IntervalIntegrable (fun _ : ℝ => L ^ 2) volume 0 1 := intervalIntegrable_const
  calc
    _ = ∫ t in (0 : ℝ)..1, L ^ 2 + α ^ 2 * G t - 2 * α * deriv (f ∘ γ) t := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact hid t (by simpa only [uIcc_of_le zero_le_one] using ht)
    _ = _ := by
      rw [intervalIntegral.integral_sub (hC.add (hGint.const_mul (α ^ 2)))
        (hDint.const_mul (2 * α)), intervalIntegral.integral_add hC (hGint.const_mul (α ^ 2)),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hFTC]
      simp only [sub_zero, smul_eq_mul, one_mul]
end DifferentialGeometry
