/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.HessianDistanceVariation
import CheegerColdingNaber.Geometry.Metric.GradientAlongCurve
import DifferentialGeometry.Geometry.Comparison.Distance.Gradient
import CheegerColdingNaber.MeasureTheory.MeanOscillation

/-! First variation of the actual Pythagorean discrepancy along gradient curves. -/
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

/-- The derivative of squared radial distance minus squared scalar separation
is controlled by actual Hessian segment error and the actual unit-gradient
error. The curve has gradient velocity at the evaluation point, which must
lie off the actual cut locus and diagonal of the fixed endpoint. -/
theorem enorm_deriv_pythagorean_discrepancy_le_hessian_and_gradient_error
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x : M} {σ : ℝ → M} {t : ℝ}
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 σ t)
    (hvel : mfderiv 𝓘(ℝ, ℝ) I σ t 1 = gradFun g f (σ t))
    (hxy : (x, σ t) ∈ minimizingPairDomain g hEnorm) (hne : x ≠ σ t)
    (hpath : MapsTo (minJoin g hEnorm x (σ t)) (Icc (0 : ℝ) 1) U) :
    ‖deriv (fun s => (riemannianEDist I x (σ s)).toReal ^ 2 -
        (f (σ s) - f x) ^ 2) t‖ₑ ≤
      2 * ((riemannianEDist I x (σ t)) ^ 2 * ∫⁻ a in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm x (σ t) a) 2
          (hessTensorAt g f (minJoin g hEnorm x (σ t) a))))) +
      ENNReal.ofReal (2 * |f (σ t) - f x|) *
        ‖1 - g.inner (σ t) (gradFun g f (σ t)) (gradFun g f (σ t))‖ₑ := by
  have hρ := (enorm_distance_gradient_pairing_sub_endpoint_le_hessian
    g hEnorm hU hf hxy hne hpath).1
  have hb := enorm_distance_deriv_sub_endpoint_le_hessian g hEnorm hU hf
    (hσ.mdifferentiableAt one_ne_zero) hvel hxy hne hpath
  have hyU : σ t ∈ U := by
    simpa only [minJoin_one] using hpath (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  have hft : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f (σ t) :=
    (hf.contMDiffAt (hU.mem_nhds hyU)).of_le (by simp)
  have hdρ : DifferentiableAt ℝ (fun s => (riemannianEDist I x (σ s)).toReal) t :=
    mdifferentiableAt_iff_differentiableAt.mp
      (hρ.comp t (hσ.mdifferentiableAt one_ne_zero))
  have hdf : DifferentiableAt ℝ (fun s => f (σ s)) t :=
    mdifferentiableAt_iff_differentiableAt.mp
      (hft.mdifferentiableAt one_ne_zero |>.comp t (hσ.mdifferentiableAt one_ne_zero))
  have hgf := deriv_comp_eq_inner_grad_velocity_of_contMDiffAt g hft hσ
  rw [hvel] at hgf
  change deriv (fun s => f (σ s)) t = _ at hgf
  have hid : deriv (fun s => (riemannianEDist I x (σ s)).toReal ^ 2 -
      (f (σ s) - f x) ^ 2) t =
      2 * ((riemannianEDist I x (σ t)).toReal *
        deriv (fun s => (riemannianEDist I x (σ s)).toReal) t - (f (σ t) - f x)) +
      (2 * (f (σ t) - f x)) *
        (1 - g.inner (σ t) (gradFun g f (σ t)) (gradFun g f (σ t))) := by
    change deriv ((fun s => (riemannianEDist I x (σ s)).toReal) ^ 2 -
      (fun s => f (σ s) - f x) ^ 2) t = _
    rw [deriv_sub (hdρ.pow 2) ((hdf.sub_const (f x)).pow 2),
      deriv_pow hdρ, deriv_pow (hdf.sub_const (f x)), deriv_sub_const, hgf]
    norm_num
    ring
  rw [hid]
  apply (enorm_add_le _ _).trans
  apply add_le_add
  · rw [enorm_mul]
    have htwo : ‖(2 : ℝ)‖ₑ = 2 := Real.enorm_natCast 2
    rw [htwo]
    exact mul_le_mul' le_rfl hb
  · rw [enorm_mul]
    apply le_of_eq
    congr 1
    rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
end DifferentialGeometry
