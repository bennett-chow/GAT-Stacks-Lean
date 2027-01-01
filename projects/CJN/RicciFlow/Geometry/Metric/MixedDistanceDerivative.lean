/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.GradientDistanceDerivative
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Actual mixed-endpoint squared-distance derivatives along a gradient
curve, controlled by minimizing-geodesic Hessian integrals. Smooth upper
supports account for cut points; no differentiable-distance formula is assumed. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- At actual distance differentiability times, the derivative of the
half squared distance from a gradient-moving endpoint to a fixed endpoint
differs from the original potential difference by the geodesic Hessian
Taylor error. Smooth upper supports handle the cut locus. -/
theorem abs_deriv_half_sq_distance_gradient_sub_potential_le_unit_hessian
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (p : M) (u : TangentSpace I p) (ell : ℝ)
    (hell : 0 < ell) (hu : g.inner p u u = 1)
    (hmin : dist p (intrinsicGeodesic g hEnorm p u ell) = ell)
    (hpath : MapsTo (intrinsicGeodesic g hEnorm p u) (Icc 0 ell) U)
    (ξ : ℝ → M) (t : ℝ) (hξ : ξ t = p)
    (hX : HasMFDerivAt 𝓘(ℝ, ℝ) I ξ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (gradFun g f (ξ t))))
    (hD : DifferentiableAt ℝ (fun s => dist (ξ s)
      (intrinsicGeodesic g hEnorm p u ell)) t) :
    |deriv (fun s => dist (ξ s) (intrinsicGeodesic g hEnorm p u ell) ^ 2 / 2) t -
      (f p - f (intrinsicGeodesic g hEnorm p u ell))| ≤
      ell * ∫ s in Icc (0 : ℝ) ell, Real.sqrt
        (normSq0S g (intrinsicGeodesic g hEnorm p u s) 2
          (hessTensorAt g f (intrinsicGeodesic g hEnorm p u s))) := by
  obtain ⟨ρ, τ, hρ, _hτ, hcontact, hupper, hgradρ, _hgradτ⟩ :=
    Geometry.Topology.exists_two_endpoint_distance_upper_supports g hEnorm p u ell hell hu hmin
  let y := intrinsicGeodesic g hEnorm p u ell
  let φ := fun s => ρ (ξ s) + τ y
  have hρmd : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ (ξ t) := by
    rw [hξ]
    exact hρ.mdifferentiableAt (by simp)
  have hder := hasDerivAt_comp_of_gradient_velocity g hρmd hX
  have hpair : g.inner (ξ t) (gradFun g ρ (ξ t)) (gradFun g f (ξ t)) =
      -g.inner p (gradFun g f p) u := by
    rw [hξ, inner_gradFun]
    have he := inner_gradientFun g ρ p (gradFun g f p)
    change g.inner p (gradientFun g ρ p) (gradFun g f p) =
      mfderiv I 𝓘(ℝ, ℝ) ρ p (gradFun g f p) at he
    rw [← he, hgradρ, map_neg, neg_apply, g.symm p u]
  rw [hpair] at hder
  have hφ : HasDerivAt φ (-g.inner p (gradFun g f p) u) t := hder.add_const _
  have hφt : φ t = ell := by simpa only [φ, y, hξ] using hcontact
  have hφupper : ∀ᶠ s in 𝓝 t, dist (ξ s) y ≤ φ s := by
    have hp : ContinuousAt (fun s => (ξ s, y)) t :=
      hX.continuousAt.prodMk continuousAt_const
    have hupp : ∀ᶠ z : M × M in 𝓝 (ξ t, y), dist z.1 z.2 ≤ ρ z.1 + τ z.2 := by
      simpa only [hξ, y] using hupper
    exact hp.eventually hupp
  have hlocal : IsLocalMin (fun s => φ s - dist (ξ s) y) t := by
    change ∀ᶠ s in 𝓝 t, φ t - dist (ξ t) y ≤ φ s - dist (ξ s) y
    rw [hφt, hξ, hmin, sub_self]
    exact hφupper.mono (fun _ hs => sub_nonneg.mpr hs)
  have hzero := hlocal.hasDerivAt_eq_zero (hφ.sub hD.hasDerivAt)
  have hprime : deriv (fun s => dist (ξ s) y) t = -g.inner p (gradFun g f p) u := by
    linarith
  have hhalf : HasDerivAt (fun s => dist (ξ s) y ^ 2 / 2)
      (-ell * g.inner p (gradFun g f p) u) t := by
    convert (hD.hasDerivAt.pow 2).div_const 2 using 1
    rw [hξ, hmin, hprime]
    ring
  rw [hhalf.deriv]
  have htaylor := abs_taylor_one_unit_geodesic_le g hEnorm hU hf p u hu hell.le hpath
  convert htaylor using 1
  congr 1
  ring
end RicciFlow.Geometry.Operator

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual derivative of the half squared distance to a fixed point
has the Euclidean potential-difference formula up to the canonical
minimizing segment's length-squared Hessian average. -/
theorem abs_deriv_half_sq_distance_gradient_sub_potential_le_minJoin_hessian
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (p q : M) (hpath : MapsTo (minJoin g hEnorm p q) (Icc (0 : ℝ) 1) U)
    (ξ : ℝ → M) (t : ℝ) (hξ : ξ t = p)
    (hX : HasMFDerivAt 𝓘(ℝ, ℝ) I ξ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (gradFun g f (ξ t))))
    (hD : DifferentiableAt ℝ (fun s => dist (ξ s) q) t) :
    |deriv (fun s => dist (ξ s) q ^ 2 / 2) t - (f p - f q)| ≤
      dist p q ^ 2 * (∫ s in Icc (0 : ℝ) 1,
        Real.sqrt (normSq0S g (minJoin g hEnorm p q s) 2
          (hessTensorAt g f (minJoin g hEnorm p q s)))) := by
  by_cases hpq : p = q
  · have hmin : IsLocalMin (fun s => dist (ξ s) q ^ 2 / 2) t := by
      change ∀ᶠ s in 𝓝 t, dist (ξ t) q ^ 2 / 2 ≤ dist (ξ s) q ^ 2 / 2
      rw [hξ, hpq, dist_self]
      norm_num only [zero_pow (by decide : 2 ≠ 0), zero_div]
      exact Eventually.of_forall fun s => div_nonneg (sq_nonneg _) (by norm_num)
    rw [hmin.deriv_eq_zero, hpq, sub_self, sub_zero, abs_zero, dist_self]
    norm_num
  let d := dist p q
  let v := minimizingVec g hEnorm p q
  let w : TangentSpace I p := d⁻¹ • v
  let Hf := fun x => Real.sqrt (normSq0S g x 2 (hessTensorAt g f x))
  have hd : 0 < d := dist_pos.mpr hpq
  have hvlen : Real.sqrt (g.inner p v v) = d := by
    have hv := minimizingVec_len g hEnorm p q
    rw [← IsRiemannianManifold.out (I := I), edist_dist,
      ENNReal.toReal_ofReal dist_nonneg] at hv
    exact hv
  have hvv : g.inner p v v = d ^ 2 := by
    rw [← Real.sq_sqrt (metric_inner_self_nonneg g p v), hvlen]
  have hw : g.inner p w w = 1 := by
    change g.inner p (d⁻¹ • v) (d⁻¹ • v) = 1
    rw [gInner_smul_self, hvv, ← mul_pow, inv_mul_cancel₀ hd.ne', one_pow]
  have hgeo (s : ℝ) : intrinsicGeodesic g hEnorm p w s = minJoin g hEnorm p q (s / d) := by
    change intrinsicGeodesic g hEnorm p (d⁻¹ • v) s = intrinsicGeodesic g hEnorm p v (s / d)
    simpa only [div_eq_mul_inv, mul_comm] using
      intrinsicGeo_smul_apply g hEnorm p v d⁻¹ s
  have hend : intrinsicGeodesic g hEnorm p w d = q := by
    rw [hgeo, div_self hd.ne', minJoin_one]
  have hmin : dist p (intrinsicGeodesic g hEnorm p w d) = d := by rw [hend]
  have hpath' : MapsTo (intrinsicGeodesic g hEnorm p w) (Icc 0 d) U := by
    intro s hs
    rw [hgeo]
    exact hpath ⟨div_nonneg hs.1 hd.le, (div_le_one hd).mpr hs.2⟩
  have heq : (∫ s in Icc (0 : ℝ) d, Hf (intrinsicGeodesic g hEnorm p w s)) =
      d * ∫ s in Icc (0 : ℝ) 1, Hf (minJoin g hEnorm p q s) := by
    simp_rw [hgeo]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hd.le,
      intervalIntegral.integral_comp_div (fun s => Hf (minJoin g hEnorm p q s)) hd.ne',
      zero_div, div_self hd.ne', smul_eq_mul,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  have hD' : DifferentiableAt ℝ (fun s => dist (ξ s) (intrinsicGeodesic g hEnorm p w d)) t := by
    simpa only [hend] using hD
  have hh := abs_deriv_half_sq_distance_gradient_sub_potential_le_unit_hessian g hEnorm hU hf
    p w d hd hw hmin hpath' ξ t hξ hX hD'
  rw [hend] at hh
  change |deriv (fun s => dist (ξ s) q ^ 2 / 2) t - (f p - f q)| ≤
    d * ∫ s in Icc (0 : ℝ) d, Hf (intrinsicGeodesic g hEnorm p w s) at hh
  rw [heq] at hh
  simpa only [pow_two, mul_assoc] using hh
end RicciFlow.Geometry.Operator
