/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.HessianEndpointDerivative
import CheegerColdingNaber.Geometry.Metric.GradientAlongCurve
import DifferentialGeometry.Geometry.Comparison.Distance.Gradient
import CheegerColdingNaber.MeasureTheory.MeanOscillation

/-! Actual radial distance-gradient pairing controlled by Hessian segment error. -/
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

/-- Away from the actual cut locus and diagonal, the radial distance is
differentiable and its distance-weighted gradient pairing with a smooth scalar
field is close to the scalar endpoint increment. This supplies the radial
first-variation input without assuming a distance derivative formula. -/
theorem enorm_distance_gradient_pairing_sub_endpoint_le_hessian
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x y : M}
    (hxy : (x, y) ∈ minimizingPairDomain g hEnorm) (hne : x ≠ y)
    (hpath : MapsTo (minJoin g hEnorm x y) (Icc (0 : ℝ) 1) U) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z : M => (riemannianEDist I x z).toReal) y ∧
    ‖(riemannianEDist I x y).toReal * g.inner y
        (gradientFun g (fun z : M => (riemannianEDist I x z).toReal) y) (gradFun g f y) -
      (f y - f x)‖ₑ ≤ (riemannianEDist I x y) ^ 2 * ∫⁻ a in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm x y a) 2
          (hessTensorAt g f (minJoin g hEnorm x y a)))) := by
  change ∃ v : TangentSpace I x, v ∈ SegmentInt g hEnorm x ∧
    expMapIntrinsic g hEnorm x v = y at hxy
  obtain ⟨v, hv, hy⟩ := hxy
  have hv0 : v ≠ 0 := by
    intro hz
    subst v
    have hxp : x = y := by simpa only [expMapIntrinsic_zero] using hy
    exact hne hxp
  have hm : minimizingVec g hEnorm x y = v := by
    rw [← hy]
    exact minimizingVec_exp_eq_of_mem_segmentInt g hEnorm x hv
  subst y
  let y := expMapIntrinsic g hEnorm x v
  have hρ := dist_grad_radial g hEnorm hv hv0
  dsimp only at hρ
  let γ := minJoin g hEnorm x y
  have hyU : y ∈ U := by
    simpa only [minJoin_one] using hpath (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  have hfy : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f (intrinsicGeodesic g hEnorm x v 1) :=
    (hf.contMDiffAt (hU.mem_nhds hyU)).of_le (by simp)
  have hder := deriv_comp_eq_inner_grad_velocity_of_contMDiffAt g hfy
    ((intrinsicGeodesic_contMDiff g hEnorm x v).of_le (by simp)).contMDiffAt
  have hlen : (riemannianEDist I x y).toReal = Real.sqrt (g.inner x v v) := by
    rw [← minimizingVec_len g hEnorm x y, hm]
  have hpos : 0 < Real.sqrt (g.inner x v v) := Real.sqrt_pos.mpr (g.pos x v hv0)
  have hγeq : γ = intrinsicGeodesic g hEnorm x v := by
    funext t
    exact minJoin_exp_eq_of_mem_segmentInt g hEnorm x hv t
  let W : TangentSpace I y := (intrinsicVelocityLift g hEnorm x v 1).snd
  have hgrad : gradientFun g (fun z : M => (riemannianEDist I x z).toReal) y =
      (Real.sqrt (g.inner x v v))⁻¹ • W := hρ.2
  have hinner : (riemannianEDist I x y).toReal * g.inner y
      (gradientFun g (fun z : M => (riemannianEDist I x z).toReal) y) (gradFun g f y) =
      deriv (f ∘ γ) 1 := by
    rw [hlen, hgrad, map_smul, smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hpos.ne', one_mul]
    rw [hγeq, hder]
    change g.inner y W (gradFun g f y) = g.inner y (gradFun g f y) W
    exact g.symm _ _ _
  refine ⟨hρ.1, ?_⟩
  rw [hinner]
  exact enorm_deriv_minJoin_sub_endpoint_difference_le_hessian g hEnorm hU hf
    x y hpath (by simp)
end DifferentialGeometry
