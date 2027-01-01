/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.QuadraticSegment
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.RadialVelocity
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianDistanceDifferentiableVariation

/-! The approximate cone distance differential equation along minimizing radial geodesics. -/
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


/-- The first variation of squared distance along a curve, with the Euclidean
quadratic term and the radial Hessian error on the terminal minimizing geodesic. -/
theorem enorm_distance_deriv_sub_quadratic_le (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm g) {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x : M} {σ : ℝ → M} {t : ℝ}
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 σ t)
    (hd : DifferentiableAt ℝ (fun s => (riemannianEDist I x (σ s)).toReal) t)
    (hpath : MapsTo (minJoin g hg x (σ t)) (Icc (0 : ℝ) 1) U) (k : ℝ) :
    let D := (riemannianEDist I x (σ t)).toReal
    let W := k • mfderiv 𝓘(ℝ, ℝ) I σ t 1 - gradFun g f (σ t)
    let γ := minJoin g hg x (σ t)
    ‖k * (D * deriv (fun s => (riemannianEDist I x (σ s)).toReal) t) -
      (f (σ t) - f x + D ^ 2)‖ₑ ≤
      (riemannianEDist I x (σ t)) ^ 2 * (∫⁻ a in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (normSq0S g (γ a) 2
          (hessTensorAt g f (γ a) - (2 : ℝ) • metricTensor0S g (γ a))))) +
        ENNReal.ofReal (D * Real.sqrt (g.inner (σ t) W W)) := by
  intro D W γ
  by_cases hsame : x = σ t
  · have hz : D = 0 := by simp [D, hsame, riemannianEDist_self]
    rw [hsame, hz, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, zero_mul, mul_zero,
      sub_zero, enorm_zero]
    exact bot_le
  let V := mfderiv 𝓘(ℝ, ℝ) I σ t 1
  let F := gradFun g f (σ t)
  let A : TangentSpace I (σ t) := mfderiv 𝓘(ℝ, ℝ) I γ 1 1
  have hγone : γ 1 = σ t := minJoin_one g hg x (σ t)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    intrinsicGeodesic_contMDiff g hg x (minimizingVec g hg x (σ t))
  have hpoint : γ 1 ∈ U := hpath (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  have hc := deriv_comp_eq_inner_grad_velocity_of_contMDiffAt g
    ((hf.contMDiffAt (hU.mem_nhds hpoint)).of_le (by simp))
    ((hγ.of_le (by simp)).contMDiffAt (x := 1))
  rw [hγone] at hc
  change deriv (f ∘ γ) 1 = g.inner (σ t) F A at hc
  have hb := enorm_deriv_minJoin_sub_quadratic_increment g hg hU hf x (σ t) hpath
  change ‖deriv (f ∘ γ) 1 - (f (σ t) - f x + D^2)‖ₑ ≤ _ at hb
  rw [hc, g.symm (σ t) F A] at hb
  have hs : g.inner (σ t) A A = D ^ 2 := by
    have hspeed := intrinsicGeodesic_speedSq_eq g hg x (minimizingVec g hg x (σ t)) 1
    have hsq := congrArg (fun z : ℝ => z ^ 2) (minimizingVec_len g hg x (σ t))
    rw [Real.sq_sqrt (metric_inner_self_nonneg g _ _)] at hsq
    have hresult := hspeed.trans hsq
    change g.inner (γ 1) A A = D ^ 2 at hresult
    rwa [hγone] at hresult
  have hfirst := distance_mul_deriv_comp_eq_inner_minJoin_velocity g hg x hσ hsame hd
  change D * _ = g.inner (σ t) A V at hfirst
  rw [hfirst]
  have hid : k * g.inner (σ t) A V - (f (σ t) - f x + D ^ 2) =
      (g.inner (σ t) A F - (f (σ t) - f x + D ^ 2)) + g.inner (σ t) A W := by
    change _ = _ + g.inner (σ t) A (k • V - F)
    simp only [map_sub, map_smul, smul_eq_mul]
    ring
  rw [hid]
  apply (enorm_add_le _ _).trans
  apply add_le_add hb
  rw [← ofReal_norm, Real.norm_eq_abs]
  apply ENNReal.ofReal_le_ofReal
  have hcs := abs_inner_le_sqrt_mul_sqrt g (σ t) A W
  rwa [hs, Real.sqrt_sq (show 0 ≤ D from ENNReal.toReal_nonneg)] at hcs

end DifferentialGeometry
