/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.HessianFirstOrder
import DifferentialGeometry.Geometry.Comparison.Soul.SbrRightFirstVariation

/-! Hessian-controlled first variation of the actual metric distance under
gradient motion. Smooth upper supports handle cut-locus points. These are
local first-variation estimates, not a metric product approximation. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology


namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Exponential
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Simultaneously following the actual gradient at two endpoints changes
metric distance at upper-right rate at most the Hessian integral on a
minimizing geodesic. No differentiability of distance at the cut locus is assumed. -/
theorem upper_right_distance_slope_gradient_le_hessian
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
    (hX : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I ξ (Ici t) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (gradFun g f p)))
    (hY : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I ζ (Ici t) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (gradFun g f (intrinsicGeodesic g hEnorm p u ell)))) :
    ∀ c : ℝ,
      (∫ s in Icc (0 : ℝ) ell, Real.sqrt
        (normSq0S g (intrinsicGeodesic g hEnorm p u s) 2
          (hessTensorAt g f (intrinsicGeodesic g hEnorm p u s)))) < c →
      ∀ᶠ s in 𝓝[>] t, slope (fun s => dist (ξ s) (ζ s)) t s < c := by
  have hb := abs_gradient_pairing_sub_unit_geodesic_le g hEnorm hU hf p u hu hell.le hpath
  intro c hc
  have hcoef : -g.inner p (gradFun g f p) u +
      g.inner (intrinsicGeodesic g hEnorm p u ell)
        (gradFun g f (intrinsicGeodesic g hEnorm p u ell))
        (mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic g hEnorm p u) ell 1) < c := by
    have hh := (le_abs_self _).trans_lt (hb.trans_lt hc)
    convert hh using 1
    ring
  have hcoef' : -g.inner p
      (((1 : ℝ →L[ℝ] ℝ).smulRight (gradFun g f p)) 1) u +
      g.inner (intrinsicGeodesic g hEnorm p u ell)
        (((1 : ℝ →L[ℝ] ℝ).smulRight
          (gradFun g f (intrinsicGeodesic g hEnorm p u ell))) 1)
        (Variation.curveVelocity (I := I) (intrinsicGeodesic g hEnorm p u) ell) < c := by
    convert! hcoef using 1
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul,
        Variation.curveVelocity]
    rfl
  exact Geometry.Topology.upper_right_first_variation_of_minimizing_geodesic
    g hEnorm p u ell hell hu hmin ξ ζ t hξ hζ _ _ hX hY c hcoef'

end
end RicciFlow.Geometry.Operator

namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Exponential

section Chain
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Along a curve with its actual gradient velocity, scalar derivatives
are the actual gradient pairings. -/
theorem hasDerivAt_comp_of_gradient_velocity
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {γ : ℝ → M} {t : ℝ}
    (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h (γ t))
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (gradFun g f (γ t)))) :
    HasDerivAt (fun s => h (γ s))
      (g.inner (γ t) (gradFun g h (γ t)) (gradFun g f (γ t))) t := by
  have hd := Analysis.Calculus.hasDerivAt_comp_mfderiv_along I h γ t hh hγ.mdifferentiableAt
  change HasDerivAt (fun s => h (γ s))
    (mfderiv I 𝓘(ℝ, ℝ) h (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)) t at hd
  rw [hγ.mfderiv] at hd
  change HasDerivAt (fun s => h (γ s))
    (mfderiv I 𝓘(ℝ, ℝ) h (γ t)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (gradFun g f (γ t))) (1 : ℝ))) t at hd
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] at hd
  rw [inner_gradFun]
  exact hd
end Chain

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Moving one endpoint in the actual gradient direction gives the
Pythagorean first-variation estimate for half squared distance. The error
is length times the full Hessian integral, including at the cut locus. -/
theorem upper_right_half_sq_distance_gradient_le_hessian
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
      ((1 : ℝ →L[ℝ] ℝ).smulRight (gradFun g f (ξ t)))) :
    ∀ c : ℝ,
      f p - f (intrinsicGeodesic g hEnorm p u ell) + ell *
        (∫ s in Icc (0 : ℝ) ell, Real.sqrt
          (normSq0S g (intrinsicGeodesic g hEnorm p u s) 2
            (hessTensorAt g f (intrinsicGeodesic g hEnorm p u s)))) < c →
      ∀ᶠ s in 𝓝[>] t,
        slope (fun s => (dist (ξ s) (intrinsicGeodesic g hEnorm p u ell)) ^ 2 / 2) t s < c := by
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
  have hψ : HasDerivAt (fun s => φ s ^ 2 / 2)
      (-ell * g.inner p (gradFun g f p) u) t := by
    convert (hφ.pow 2).div_const 2 using 1
    simp only [hφt]
    ring
  have hψvalue : φ t ^ 2 / 2 = (dist (ξ t) y) ^ 2 / 2 := by
    rw [hφt, hξ, hmin]
  have hψupper : ∀ᶠ s in 𝓝[>] t, (dist (ξ s) y) ^ 2 / 2 ≤ φ s ^ 2 / 2 := by
    filter_upwards [nhdsWithin_le_nhds hφupper] with s hs
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg hs 2) (by norm_num)
  have htaylor := abs_taylor_one_unit_geodesic_le g hEnorm hU hf p u hu hell.le hpath
  have hcoef : -ell * g.inner p (gradFun g f p) u ≤
      f p - f y + ell * (∫ s in Icc (0 : ℝ) ell, Real.sqrt
        (normSq0S g (intrinsicGeodesic g hEnorm p u s) 2
          (hessTensorAt g f (intrinsicGeodesic g hEnorm p u s)))) := by
    have hh := (le_abs_self _).trans htaylor
    dsimp only [y]
    linarith
  intro c hc
  exact Geometry.Topology.eventually_right_slope_lt_of_upper_support
    hψ.hasDerivWithinAt hψvalue hψupper (hcoef.trans_lt hc)
end
end RicciFlow.Geometry.Operator
