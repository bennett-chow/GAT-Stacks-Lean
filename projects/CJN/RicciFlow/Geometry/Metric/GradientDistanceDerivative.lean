/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.GradientDistanceVariation
import DifferentialGeometry.Geometry.Comparison.Convexity.Geodesic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Actual distance derivatives under gradient endpoint motion are controlled
by Hessian integrals along minimizing geodesics. Smooth upper supports handle
cut points, and the nonnegative-distance minimum handles coincident endpoints. -/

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
/-- Wherever the actual endpoint distance is differentiable in time,
its absolute derivative under gradient motion is controlled by the actual
Hessian integral. Smooth upper supports justify the formula at cut points. -/
theorem abs_deriv_distance_comp_gradient_le_unit_hessian
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (p : M) (u : TangentSpace I p) (ell : ℝ)
    (hell : 0 < ell) (hu : g.inner p u u = 1)
    (hmin : dist p (intrinsicGeodesic g hEnorm p u ell) = ell)
    (hpath : MapsTo (intrinsicGeodesic g hEnorm p u) (Icc 0 ell) U)
    (ξ ζ : ℝ → M) (t : ℝ)
    (hξ : ξ t = p) (hζ : ζ t = intrinsicGeodesic g hEnorm p u ell)
    (hX : HasMFDerivAt 𝓘(ℝ, ℝ) I ξ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (gradFun g f (ξ t))))
    (hY : HasMFDerivAt 𝓘(ℝ, ℝ) I ζ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (gradFun g f (ζ t))))
    (hD : DifferentiableAt ℝ (fun s => dist (ξ s) (ζ s)) t) :
    |deriv (fun s => dist (ξ s) (ζ s)) t| ≤
      ∫ s in Icc (0 : ℝ) ell, Real.sqrt
        (normSq0S g (intrinsicGeodesic g hEnorm p u s) 2
          (hessTensorAt g f (intrinsicGeodesic g hEnorm p u s))) := by
  obtain ⟨ρ, τ, hρ, hτ, hcontact, hupper, hgradρ, hgradτ⟩ :=
    Geometry.Topology.exists_two_endpoint_distance_upper_supports g hEnorm p u ell hell hu hmin
  let y := intrinsicGeodesic g hEnorm p u ell
  let φ := fun s => ρ (ξ s) + τ (ζ s)
  let C := -g.inner p (gradFun g f p) u +
    g.inner y (gradFun g f y) (mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic g hEnorm p u) ell 1)
  have hρmd : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ (ξ t) := by
    rw [hξ]
    exact hρ.mdifferentiableAt (by simp)
  have hτmd : MDifferentiableAt I 𝓘(ℝ, ℝ) τ (ζ t) := by
    rw [hζ]
    exact hτ.mdifferentiableAt (by simp)
  have hdρ := hasDerivAt_comp_of_gradient_velocity g hρmd hX
  have hdτ := hasDerivAt_comp_of_gradient_velocity g hτmd hY
  have hpairρ : g.inner (ξ t) (gradFun g ρ (ξ t)) (gradFun g f (ξ t)) =
      -g.inner p (gradFun g f p) u := by
    rw [hξ, inner_gradFun]
    have he := inner_gradientFun g ρ p (gradFun g f p)
    change g.inner p (gradientFun g ρ p) (gradFun g f p) =
      mfderiv I 𝓘(ℝ, ℝ) ρ p (gradFun g f p) at he
    rw [← he, hgradρ, map_neg, neg_apply, g.symm p u]
  have hpairτ : g.inner (ζ t) (gradFun g τ (ζ t)) (gradFun g f (ζ t)) =
      g.inner y (gradFun g f y)
        (mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic g hEnorm p u) ell 1) := by
    rw [hζ, inner_gradFun]
    have he := inner_gradientFun g τ y (gradFun g f y)
    change g.inner y (gradientFun g τ y) (gradFun g f y) =
      mfderiv I 𝓘(ℝ, ℝ) τ y (gradFun g f y) at he
    rw [← he]
    change g.inner y (gradientFun g τ y) (gradFun g f y) = _
    rw [hgradτ]
    exact g.symm y _ _
  rw [hpairρ] at hdρ
  rw [hpairτ] at hdτ
  have hφ : HasDerivAt φ C t := hdρ.add hdτ
  have hvalue : φ t = dist (ξ t) (ζ t) := by
    change ρ (ξ t) + τ (ζ t) = _
    rw [hξ, hζ, hcontact, hmin]
  have hupp : ∀ᶠ s in 𝓝 t, dist (ξ s) (ζ s) ≤ φ s := by
    have hp : ContinuousAt (fun s => (ξ s, ζ s)) t :=
      hX.continuousAt.prodMk hY.continuousAt
    have he : ∀ᶠ z : M × M in 𝓝 (ξ t, ζ t), dist z.1 z.2 ≤ ρ z.1 + τ z.2 := by
      simpa only [hξ, hζ] using hupper
    exact hp.eventually he
  have hlocal : IsLocalMin (fun s => φ s - dist (ξ s) (ζ s)) t := by
    change ∀ᶠ s in 𝓝 t, φ t - dist (ξ t) (ζ t) ≤ φ s - dist (ξ s) (ζ s)
    rw [hvalue, sub_self]
    exact hupp.mono fun s hs => sub_nonneg.mpr hs
  have heq := hlocal.hasDerivAt_eq_zero (hφ.sub hD.hasDerivAt)
  have hder : deriv (fun s => dist (ξ s) (ζ s)) t = C := (sub_eq_zero.mp heq).symm
  rw [hder]
  have hh := abs_gradient_pairing_sub_unit_geodesic_le g hEnorm hU hf p u hu hell.le hpath
  convert hh using 1
  congr 1
  dsimp only [C, y]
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
/-- At differentiability times, actual endpoint motion along the same
local gradient has distance derivative bounded in absolute value by the
canonical minimizing segment's Hessian integral. Coincident endpoints
are handled by the local minimum of the nonnegative distance function. -/
theorem abs_deriv_distance_comp_gradient_le_minJoin_hessian
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (p q : M) (hpath : MapsTo (minJoin g hEnorm p q) (Icc (0 : ℝ) 1) U)
    (ξ ζ : ℝ → M) (t : ℝ) (hξ : ξ t = p) (hζ : ζ t = q)
    (hX : HasMFDerivAt 𝓘(ℝ, ℝ) I ξ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (gradFun g f (ξ t))))
    (hY : HasMFDerivAt 𝓘(ℝ, ℝ) I ζ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (gradFun g f (ζ t))))
    (hD : DifferentiableAt ℝ (fun s => dist (ξ s) (ζ s)) t) :
    |deriv (fun s => dist (ξ s) (ζ s)) t| ≤
      dist p q * (∫ s in Icc (0 : ℝ) 1,
        Real.sqrt (normSq0S g (minJoin g hEnorm p q s) 2
          (hessTensorAt g f (minJoin g hEnorm p q s)))) := by
  by_cases hpq : p = q
  · have hmin : IsLocalMin (fun s => dist (ξ s) (ζ s)) t := by
      change ∀ᶠ s in 𝓝 t, dist (ξ t) (ζ t) ≤ dist (ξ s) (ζ s)
      rw [hξ, hζ, hpq, dist_self]
      exact Eventually.of_forall fun s => dist_nonneg
    rw [hmin.deriv_eq_zero, abs_zero, hpq, dist_self, zero_mul]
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
  have hh := abs_deriv_distance_comp_gradient_le_unit_hessian g hEnorm hU hf
    p w d hd hw hmin hpath' ξ ζ t hξ (hζ.trans hend.symm) hX hY hD
  change |deriv (fun s => dist (ξ s) (ζ s)) t| ≤
    ∫ s in Icc (0 : ℝ) d, Hf (intrinsicGeodesic g hEnorm p w s) at hh
  rw [heq] at hh
  exact hh
end RicciFlow.Geometry.Operator
