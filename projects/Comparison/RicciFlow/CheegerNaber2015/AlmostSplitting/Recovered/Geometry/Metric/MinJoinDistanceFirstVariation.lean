/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.GradientAlongCurve
import DifferentialGeometry.Geometry.Comparison.Toponogov.PrescribedDistanceSupport
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Distance first variation along a differentiable curve at possible cut points. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Geodesic Geometry.Riemannian.Exponential
open Geometry.Riemannian.VolumeComparison Geometry.Comparison.Toponogov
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

/-- Whenever distance along the curve is differentiable and the endpoints are
distinct, its derivative pairs with the terminal velocity of the actual chosen
minimizing geodesic. No regular-pair or ambient distance smoothness is assumed.
The proof uses the smooth upper support for that prescribed minimizing geodesic. -/
theorem distance_mul_deriv_comp_eq_inner_minJoin_velocity
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (x : M) {σ : ℝ → M} {t : ℝ}
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 σ t) (hne : x ≠ σ t)
    (hd : DifferentiableAt ℝ (fun s => (riemannianEDist I x (σ s)).toReal) t) :
    (riemannianEDist I x (σ t)).toReal *
        deriv (fun s => (riemannianEDist I x (σ s)).toReal) t =
      g.inner (σ t) (mfderiv 𝓘(ℝ, ℝ) I (minJoin g hEnorm x (σ t)) 1 1)
        (mfderiv 𝓘(ℝ, ℝ) I σ t 1) := by
  let v := minimizingVec g hEnorm x (σ t)
  let γ := minJoin g hEnorm x (σ t)
  let L := (riemannianEDist I x (σ t)).toReal
  let W : TangentSpace I (σ t) := mfderiv 𝓘(ℝ, ℝ) I γ 1 1
  have hγone : γ 1 = σ t := minJoin_one g hEnorm x (σ t)
  have hv0 : v ≠ 0 := by
    intro hz
    have he := minimizingVec_exp g hEnorm x (σ t)
    change expMapIntrinsic g hEnorm x v = σ t at he
    rw [hz, expMapIntrinsic_zero] at he
    exact hne he
  have hpos : 0 < g.inner x v v := g.pos x v hv0
  have hlen : Real.sqrt (g.inner x v v) = L := minimizingVec_len g hEnorm x (σ t)
  have hL : 0 < L := hlen ▸ Real.sqrt_pos.mpr hpos
  have hmin : Real.sqrt (g.inner x v v) = (riemannianEDist I x (γ 1)).toReal := by
    rw [hγone]
    exact hlen
  obtain ⟨rho, hrho, hvalue, hupper, hgrad⟩ :=
    smooth_distance_upper_support_of_minimizing_exp g hEnorm x v hpos hmin
  change ContMDiffAt I 𝓘(ℝ, ℝ) ∞ rho (γ 1) at hrho
  change rho (γ 1) = Real.sqrt (g.inner x v v) at hvalue
  change ∀ᶠ y in 𝓝 (γ 1), (riemannianEDist I x y).toReal ≤ rho y at hupper
  change (gradientFun g rho (γ 1) : E) =
    (Real.sqrt (g.inner x v v))⁻¹ • (mfderiv 𝓘(ℝ, ℝ) I γ 1 1 : E) at hgrad
  rw [hγone] at hrho hvalue hupper hgrad
  rw [hlen] at hvalue hgrad
  have hgrad' : gradientFun g rho (σ t) = L⁻¹ • W := hgrad
  have hdrho : DifferentiableAt ℝ (fun s => rho (σ s)) t :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((hrho.mdifferentiableAt (by simp)).comp t (hσ.mdifferentiableAt one_ne_zero))
  have hlocal : IsLocalMin (fun s => rho (σ s) - (riemannianEDist I x (σ s)).toReal) t := by
    have hu := hσ.continuousAt.eventually hupper
    filter_upwards [hu] with s hs
    change rho (σ t) - L ≤ rho (σ s) - (riemannianEDist I x (σ s)).toReal
    rw [hvalue, sub_self]
    exact sub_nonneg.mpr hs
  have hz := hlocal.deriv_eq_zero
  change deriv ((fun s => rho (σ s)) -
    (fun s => (riemannianEDist I x (σ s)).toReal)) t = 0 at hz
  rw [deriv_sub hdrho hd] at hz
  have hder := deriv_comp_eq_inner_grad_velocity_of_contMDiffAt g
    (hrho.of_le (by simp)) hσ
  change deriv (fun s => rho (σ s)) t =
    g.inner (σ t) (gradientFun g rho (σ t)) (mfderiv 𝓘(ℝ, ℝ) I σ t 1) at hder
  rw [hgrad'] at hder
  simp only [map_smul, smul_apply, smul_eq_mul] at hder
  change L * deriv (fun s => (riemannianEDist I x (σ s)).toReal) t =
    g.inner (σ t) W (mfderiv 𝓘(ℝ, ℝ) I σ t 1)
  rw [← sub_eq_zero.mp hz, hder]
  rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
end DifferentialGeometry
