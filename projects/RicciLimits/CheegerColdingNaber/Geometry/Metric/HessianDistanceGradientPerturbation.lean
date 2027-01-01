/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.HessianDistanceGradient
import CheegerColdingNaber.Geometry.Metric.GradientAlongCurve
import DifferentialGeometry.Geometry.Comparison.Distance.Gradient
import CheegerColdingNaber.MeasureTheory.MeanOscillation

/-! Radial first-variation errors with a controlled actual tangent direction. -/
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

private theorem distance_gradient_normSq_eq_one_of_regular_pair
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) {x y : M}
    (hxy : (x, y) ∈ minimizingPairDomain g hEnorm) (hne : x ≠ y) :
    g.inner y (gradientFun g (fun z : M => (riemannianEDist I x z).toReal) y)
      (gradientFun g (fun z : M => (riemannianEDist I x z).toReal) y) = 1 := by
  change ∃ v : TangentSpace I x, v ∈ SegmentInt g hEnorm x ∧
    expMapIntrinsic g hEnorm x v = y at hxy
  obtain ⟨v, hv, hy⟩ := hxy
  have hv0 : v ≠ 0 := by
    intro hz
    subst v
    exact hne (by simpa only [expMapIntrinsic_zero] using hy)
  subst y
  let p := expMapIntrinsic g hEnorm x v
  let W : TangentSpace I p := (intrinsicVelocityLift g hEnorm x v 1).snd
  have hrad := dist_grad_radial g hEnorm hv hv0
  have hgrad : gradientFun g (fun z : M => (riemannianEDist I x z).toReal) p =
      (Real.sqrt (g.inner x v v))⁻¹ • W := hrad.2
  change g.inner p (gradientFun g (fun z : M => (riemannianEDist I x z).toReal) p)
    (gradientFun g (fun z : M => (riemannianEDist I x z).toReal) p) = 1
  rw [hgrad]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have hs : g.inner p W W = g.inner x v v :=
    intrinsicGeodesic_speedSq_eq g hEnorm x v 1
  rw [hs]
  have hp : 0 < g.inner x v v := g.pos x v hv0
  calc
    _ = (Real.sqrt (g.inner x v v) ^ 2)⁻¹ * g.inner x v v := by rw [← inv_pow]; ring
    _ = 1 := by rw [Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

/-- For any tangent direction V, the radial distance-gradient pairing differs
from α times the scalar endpoint increment by the Hessian error and the actual
metric size of V - α∇f. The source is the true regular minimizing domain. -/
theorem enorm_distance_gradient_pairing_sub_scaled_endpoint_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x y : M}
    (hxy : (x, y) ∈ minimizingPairDomain g hEnorm) (hne : x ≠ y)
    (hpath : MapsTo (minJoin g hEnorm x y) (Icc (0 : ℝ) 1) U)
    (α : ℝ) (V : TangentSpace I y) :
    ‖(riemannianEDist I x y).toReal * g.inner y
        (gradientFun g (fun z : M => (riemannianEDist I x z).toReal) y) V -
      α * (f y - f x)‖ₑ ≤
      ENNReal.ofReal |α| * ((riemannianEDist I x y) ^ 2 * ∫⁻ a in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm x y a) 2
          (hessTensorAt g f (minJoin g hEnorm x y a))))) +
      ENNReal.ofReal ((riemannianEDist I x y).toReal *
        Real.sqrt (g.inner y (V - α • gradFun g f y) (V - α • gradFun g f y))) := by
  have hb := (enorm_distance_gradient_pairing_sub_endpoint_le_hessian
    g hEnorm hU hf hxy hne hpath).2
  let D := (riemannianEDist I x y).toReal
  let R := gradientFun g (fun z : M => (riemannianEDist I x z).toReal) y
  let F := gradFun g f y
  have hunit : g.inner y R R = 1 := distance_gradient_normSq_eq_one_of_regular_pair g hEnorm
    hxy hne
  have hid : D * g.inner y R V - α * (f y - f x) =
      α * (D * g.inner y R F - (f y - f x)) + D * g.inner y R (V - α • F) := by
    simp only [map_sub, map_smul, smul_eq_mul]
    ring
  change ‖D * g.inner y R V - α * (f y - f x)‖ₑ ≤ _
  rw [hid]
  apply (enorm_add_le _ _).trans
  apply add_le_add
  · rw [enorm_mul, ← ofReal_norm, Real.norm_eq_abs]
    exact mul_le_mul' le_rfl hb
  · have hcs : ‖g.inner y R (V - α • F)‖ₑ ≤
        ENNReal.ofReal (Real.sqrt (g.inner y (V - α • F) (V - α • F))) := by
      rw [← ofReal_norm, Real.norm_eq_abs]
      apply ENNReal.ofReal_le_ofReal
      simpa only [hunit, Real.sqrt_one, one_mul] using
        abs_inner_le_sqrt_mul_sqrt g y R (V - α • F)
    rw [enorm_mul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (mul_le_mul' le_rfl hcs).trans_eq
      (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
end DifferentialGeometry
