/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonDoubling
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonHessian
import DifferentialGeometry.Analysis.Calculus.Cutoff.Profile
import DifferentialGeometry.Geometry.Operator.LaplacianLinearity
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The single-metric chart cutoff with collapse allowed

This file proves the single-metric form of Theorem W0 of the design for Lemma 9.19(b), a
Cheeger–Gromov (1991, Lemma 5.3) type cutoff: if the closure of `B(p, 2r)` is compact and
`|Rm| ≤ r⁻²` on `B(p, 2r)`, then there is a smooth `w : M → [0, 1]` with `w = 1` on `B(p, r/4)`,
`tsupport w ⊆ B(p, r/2)`, `|∇w| ≤ C/r` and `|Δw| ≤ C/r²`, where `C = C(n)` depends only on the
dimension. No injectivity radius, completeness or noncollapsing is assumed.

## Construction

Let `π = framedExpMap g p` on `B(0, 3r/2)` (Lemma C) and
`F(z) = ψ(16 ‖z‖ / r - 5)` with the cutoff profile `ψ` (`1` on `B̄(0, 3r/8)`, `0` off
`B(0, 7r/16)`). The **cover sum** `A(y) = ∑_{π z = y} F z` is smooth (Lemma P). With
`N₀ = #(π⁻¹ p ∩ B(0, r))`, finite and positive, put `w = Φ(A / N₀)` where `Φ` is a smoothed step
from `0` (below `c/4`) to `1` (above `c/2`) and `c = 1/D_W(n)` is the reciprocal doubling constant.

* `w = 1` on `B(p, r/4)`: `A(y) ≥ N_y(3r/8) ≥ N₀ / D_W(n)` (Corollary D′).
* `tsupport w ⊆ B(p, r/2)`: `A` vanishes off `{d(p, ·) ≤ 7r/16}`.
* Derivatives: near `y₀`, `A = ∑_z F ∘ σ_z` over at most `N₀` sheets (Lemma P, (F2)); each term
  is computed on a complete pullback extension `(E, gExt)` of `π^* g`, where `‖·‖` has
  `|∇‖·‖| ≤ 1` and `-1/‖z‖ ≤ Δ‖·‖ ≤ n (1/‖z‖ + 1/r)` (Lemma H).

## Main results

- `coverProfile`, `radialProfile`, `stepProfile`: the profiles and their derivative bounds.
- `coverProfile_bounds_of_pullback_extension`: `|∇F|² ≤ (16 D / r)²` and
  `|ΔF| ≤ (64 n + 256) D / r²` on a complete pullback extension (from Lemma H).
- `coverSum_derivative_bounds`: `|∇A| ≤ N₀ · 16 D / r` and `|ΔA| ≤ N₀ (64 n + 256) D / r²` on
  `M`, by the local sheet form, the transfer along `π` and the sheet count `≤ N₀` (F2).
- `exists_metricCutoff_of_curvature_bound`: **the single-metric chart cutoff** (CP-G2a).

## Deviations from the W0 design

- The cutoff is stated for every finite-dimensional inner-product model `E` with
  `0 < dim E`; the design's `𝓡 n` is the case `E = EuclideanSpace ℝ (Fin n)`.
- Lemma H is used in the form of a two-sided **Laplacian** bound for `‖·‖` together with
  the upper Hessian bound; the lower Hessian bound of the design is not needed.
- The doubling constant is `D_W(n) = 17ⁿ e^{17(n-1)/16}` (no factor `2ⁿ`), because the
  Bishop–Gromov step is done by scaling on Euclidean balls rather than on the cover.
-/

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace RicciFlow.Geometry.ChartCutoff

open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open Exponential NormalCoordinates
open DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Profile

/-- The one-variable radial profile `t ↦ ψ(16 t / r - 5)`: `1` for `t ≤ 3r/8`, `0` for
`t ≥ 7r/16`. -/
def radialProfile (r t : ℝ) : ℝ := CutoffProfile.value (16 * t / r - 5)

theorem hasDerivAt_radialProfile (r t : ℝ) :
    HasDerivAt (radialProfile r) (16 / r * deriv CutoffProfile.value (16 * t / r - 5)) t := by
  have hv : HasDerivAt CutoffProfile.value (deriv CutoffProfile.value (16 * t / r - 5))
      (16 * t / r - 5) :=
    (CutoffProfile.contDiff.differentiable (by simp) _).hasDerivAt
  have ha : HasDerivAt (fun t : ℝ => 16 * t / r - 5) (16 / r) t := by
    have h := ((hasDerivAt_id t).const_mul (16 : ℝ)).div_const r
    simpa only [mul_one, id] using h.sub_const 5
  have hc := hv.comp t ha
  rw [mul_comm] at hc
  exact hc

theorem deriv_radialProfile (r : ℝ) :
    deriv (radialProfile r) = fun t => 16 / r * deriv CutoffProfile.value (16 * t / r - 5) :=
  funext fun t => (hasDerivAt_radialProfile r t).deriv

theorem deriv_deriv_radialProfile (r : ℝ) :
    deriv (deriv (radialProfile r)) =
      fun t => (16 / r) ^ 2 * deriv (deriv CutoffProfile.value) (16 * t / r - 5) := by
  rw [deriv_radialProfile]
  funext t
  have hd : ContDiff ℝ ∞ (deriv CutoffProfile.value) :=
    (contDiff_infty_iff_deriv.1 CutoffProfile.contDiff).2
  have hv : HasDerivAt (deriv CutoffProfile.value)
      (deriv (deriv CutoffProfile.value) (16 * t / r - 5)) (16 * t / r - 5) :=
    (hd.differentiable (by simp) _).hasDerivAt
  have ha : HasDerivAt (fun t : ℝ => 16 * t / r - 5) (16 / r) t := by
    have h := ((hasDerivAt_id t).const_mul (16 : ℝ)).div_const r
    simpa only [mul_one, id] using h.sub_const 5
  have hc := (hv.comp t ha).const_mul (16 / r)
  calc _ = 16 / r * (deriv (deriv CutoffProfile.value) (16 * t / r - 5) * (16 / r)) := hc.deriv
    _ = _ := by ring

theorem differentiable_radialProfile (r : ℝ) : Differentiable ℝ (radialProfile r) :=
  fun t => (hasDerivAt_radialProfile r t).differentiableAt

theorem differentiableAt_deriv_radialProfile (r t : ℝ) :
    DifferentiableAt ℝ (deriv (radialProfile r)) t := by
  rw [deriv_radialProfile]
  have hd : ContDiff ℝ ∞ (deriv CutoffProfile.value) :=
    (contDiff_infty_iff_deriv.1 CutoffProfile.contDiff).2
  have ha : DifferentiableAt ℝ (fun t : ℝ => 16 * t / r - 5) t := by fun_prop
  exact ((hd.differentiable (by simp) _).comp t ha).const_mul _

/-- Off the transition band `3r/8 < t < 7r/16` both derivatives of the radial profile vanish. -/
theorem deriv_radialProfile_eq_zero {r t : ℝ} (hr : 0 < r)
    (ht : t ≤ 3 * r / 8 ∨ 7 * r / 16 ≤ t) :
    deriv (radialProfile r) t = 0 ∧ deriv (deriv (radialProfile r)) t = 0 := by
  rw [deriv_deriv_radialProfile, deriv_radialProfile]
  rcases ht with ht | ht
  · have hs : 16 * t / r - 5 ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hr]
      linarith
    exact ⟨by simp only [CutoffProfile.deriv_zero_of_le hs, mul_zero],
      by simp only [CutoffProfile.deriv2_zero_of_le hs, mul_zero]⟩
  · have hs : 2 ≤ 16 * t / r - 5 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hr]
      linarith
    exact ⟨by simp only [CutoffProfile.deriv_zero_of_ge hs, mul_zero],
      by simp only [CutoffProfile.deriv2_zero_of_ge hs, mul_zero]⟩

theorem abs_deriv_radialProfile_le {r : ℝ} (hr : 0 < r) (t : ℝ) :
    |deriv (radialProfile r) t| ≤ 16 / r * CutoffProfile.derivBound := by
  simp only [deriv_radialProfile]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 16 / r)]
  exact mul_le_mul_of_nonneg_left (CutoffProfile.abs_deriv_le_derivBound _) (by positivity)

theorem abs_deriv_deriv_radialProfile_le {r : ℝ} (hr : 0 < r) (t : ℝ) :
    |deriv (deriv (radialProfile r)) t| ≤ (16 / r) ^ 2 * CutoffProfile.derivBound := by
  simp only [deriv_deriv_radialProfile]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (16 / r) ^ 2)]
  exact mul_le_mul_of_nonneg_left (CutoffProfile.abs_deriv2_le_derivBound _) (by positivity)

/-- The smoothed step `t ↦ 1 - ψ(κ t)`: `0` for `κ t ≤ 1` and `1` for `κ t ≥ 2`. -/
def stepProfile (κ t : ℝ) : ℝ := 1 - CutoffProfile.value (κ * t)

theorem hasDerivAt_stepProfile (κ t : ℝ) :
    HasDerivAt (stepProfile κ) (-(κ * deriv CutoffProfile.value (κ * t))) t := by
  have hv : HasDerivAt CutoffProfile.value (deriv CutoffProfile.value (κ * t)) (κ * t) :=
    (CutoffProfile.contDiff.differentiable (by simp) _).hasDerivAt
  have ha : HasDerivAt (fun t : ℝ => κ * t) κ t := by
    simpa only [mul_one, id] using (hasDerivAt_id t).const_mul κ
  have hc := (hv.comp t ha).const_sub 1
  rw [show -(κ * deriv CutoffProfile.value (κ * t)) =
    -(deriv CutoffProfile.value (κ * t) * κ) by ring]
  exact hc

theorem deriv_stepProfile (κ : ℝ) :
    deriv (stepProfile κ) = fun t => -(κ * deriv CutoffProfile.value (κ * t)) :=
  funext fun t => (hasDerivAt_stepProfile κ t).deriv

theorem deriv_deriv_stepProfile (κ : ℝ) :
    deriv (deriv (stepProfile κ)) =
      fun t => -(κ ^ 2 * deriv (deriv CutoffProfile.value) (κ * t)) := by
  rw [deriv_stepProfile]
  funext t
  have hd : ContDiff ℝ ∞ (deriv CutoffProfile.value) :=
    (contDiff_infty_iff_deriv.1 CutoffProfile.contDiff).2
  have hv : HasDerivAt (deriv CutoffProfile.value)
      (deriv (deriv CutoffProfile.value) (κ * t)) (κ * t) :=
    (hd.differentiable (by simp) _).hasDerivAt
  have ha : HasDerivAt (fun t : ℝ => κ * t) κ t := by
    simpa only [mul_one, id] using (hasDerivAt_id t).const_mul κ
  have hc := ((hv.comp t ha).const_mul κ).neg
  calc _ = -(κ * (deriv (deriv CutoffProfile.value) (κ * t) * κ)) := hc.deriv
    _ = _ := by ring

theorem contDiff_stepProfile (κ : ℝ) : ContDiff ℝ ∞ (stepProfile κ) :=
  contDiff_const.sub (CutoffProfile.contDiff.comp (contDiff_const.mul contDiff_id))

theorem differentiableAt_deriv_stepProfile (κ t : ℝ) :
    DifferentiableAt ℝ (deriv (stepProfile κ)) t := by
  rw [deriv_stepProfile]
  have hd : ContDiff ℝ ∞ (deriv CutoffProfile.value) :=
    (contDiff_infty_iff_deriv.1 CutoffProfile.contDiff).2
  have ha : DifferentiableAt ℝ (fun t : ℝ => κ * t) t := by fun_prop
  exact (((hd.differentiable (by simp) _).comp t ha).const_mul κ).neg

theorem abs_deriv_stepProfile_le {κ : ℝ} (hκ : 0 ≤ κ) (t : ℝ) :
    |deriv (stepProfile κ) t| ≤ κ * CutoffProfile.derivBound := by
  simp only [deriv_stepProfile]
  rw [abs_neg, abs_mul, abs_of_nonneg hκ]
  exact mul_le_mul_of_nonneg_left (CutoffProfile.abs_deriv_le_derivBound _) hκ

theorem abs_deriv_deriv_stepProfile_le (κ t : ℝ) :
    |deriv (deriv (stepProfile κ)) t| ≤ κ ^ 2 * CutoffProfile.derivBound := by
  simp only [deriv_deriv_stepProfile]
  rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg κ)]
  exact mul_le_mul_of_nonneg_left (CutoffProfile.abs_deriv2_le_derivBound _) (sq_nonneg κ)

theorem stepProfile_mem_Icc (κ t : ℝ) : stepProfile κ t ∈ Icc (0 : ℝ) 1 := by
  have h := CutoffProfile.mem_Icc (κ * t)
  exact ⟨by unfold stepProfile; linarith [h.2], by unfold stepProfile; linarith [h.1]⟩

theorem stepProfile_zero (κ : ℝ) : stepProfile κ 0 = 0 := by
  unfold stepProfile
  rw [mul_zero, CutoffProfile.one_of_le_one zero_le_one, sub_self]

theorem stepProfile_eq_one {κ t : ℝ} (h : 2 ≤ κ * t) : stepProfile κ t = 1 := by
  unfold stepProfile
  rw [CutoffProfile.zero_of_two_le h, sub_zero]

variable {E : Type*} [NormedAddCommGroup E]

/-- The **cover profile** `F(z) = ψ(16 ‖z‖ / r - 5)` on the model space: `1` on `B̄(0, 3r/8)` and
`0` off `B(0, 7r/16)`. -/
def coverProfile (r : ℝ) (z : E) : ℝ := radialProfile r ‖z‖

theorem coverProfile_mem_Icc (r : ℝ) (z : E) : coverProfile r z ∈ Icc (0 : ℝ) 1 :=
  CutoffProfile.mem_Icc _

theorem coverProfile_eq_one {r : ℝ} (hr : 0 < r) {z : E} (hz : ‖z‖ ≤ 3 * r / 8) :
    coverProfile r z = 1 := by
  apply CutoffProfile.one_of_le_one
  rw [sub_le_iff_le_add, div_le_iff₀ hr]
  linarith

theorem coverProfile_eq_zero {r : ℝ} (hr : 0 < r) {z : E} (hz : 7 * r / 16 ≤ ‖z‖) :
    coverProfile r z = 0 := by
  apply CutoffProfile.zero_of_two_le
  rw [le_sub_iff_add_le, le_div_iff₀ hr]
  linarith

theorem support_coverProfile_subset {r : ℝ} (hr : 0 < r) :
    support (coverProfile (E := E) r) ⊆ Metric.closedBall (0 : E) (7 * r / 16) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hz (coverProfile_eq_zero hr (not_le.1 h).le)

/-- Near the origin the cover profile is identically `1`. -/
theorem coverProfile_eventuallyEq_one {r : ℝ} (hr : 0 < r) :
    coverProfile (E := E) r =ᶠ[𝓝 0] fun _ => 1 := by
  filter_upwards [Metric.ball_mem_nhds (0 : E) (by positivity : (0 : ℝ) < 3 * r / 8)] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact coverProfile_eq_one hr hz.le

theorem contDiff_coverProfile [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (coverProfile (E := E) r) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    exact contDiffAt_const.congr_of_eventuallyEq (coverProfile_eventuallyEq_one hr)
  · have hv : ContDiff ℝ ∞ (fun t : ℝ => radialProfile r t) := by
      unfold radialProfile
      exact CutoffProfile.contDiff.comp (by fun_prop)
    exact hv.contDiffAt.comp z (contDiffAt_norm ℝ hz)

end Profile

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- The gradient is local: functions that agree near `x` have the same gradient at `x`. -/
theorem gradientFun_congr_of_eventuallyEq (g : SmoothRiemannianMetric I N) {f f' : N → ℝ}
    {x : N} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hf' : MDifferentiableAt I 𝓘(ℝ, ℝ) f' x)
    (h : f =ᶠ[𝓝 x] f') :
    Geometry.Operator.gradientFun g f x = Geometry.Operator.gradientFun g f' x := by
  have h0 : Geometry.Operator.gradientFun g (fun y => f y - f' y) x = 0 := by
    apply Geometry.Operator.gradientFun_eq_zero_of_mfderiv_eq_zero
    have hev : (fun y => f y - f' y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      h.mono fun y hy => by simp only [hy, sub_self]
    rw [hev.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))]
    simp
  rw [Geometry.Operator.gradientFun_sub g hf hf'] at h0
  exact sub_eq_zero.1 h0

/-- The gradient vanishes where a function is locally constant. -/
theorem gradientFun_eq_zero_of_eventuallyEq_const (g : SmoothRiemannianMetric I N) {f : N → ℝ}
    {x : N} {c : ℝ} (h : f =ᶠ[𝓝 x] fun _ => c) :
    Geometry.Operator.gradientFun g f x = 0 := by
  apply Geometry.Operator.gradientFun_eq_zero_of_mfderiv_eq_zero
  rw [h.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))]
  simp

end Operators

section ProfileBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **The cover profile on a pullback extension.** Let `gExt` be a complete pullback extension on
`B̄(0, B)` with `-r⁻² ≤ sec_{gExt} ≤ r⁻²` on `B(0, B)`. Then at every `z` with
`‖z‖ < B`, `|∇F|² ≤ (16 D / r)²` and `|ΔF| ≤ (64 n + 256) D / r²`, where `D` bounds the first
two derivatives of the cutoff profile. -/
theorem coverProfile_bounds_of_pullback_extension (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) (hcomplete : RiemannianMetricComplete gExt)
    {B r : ℝ} (hr : 0 < r)
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    (hsec : ∀ z : E, ‖z‖ < B → SectionalBoundedBelowAt gExt z (-(r ^ 2)⁻¹))
    (hcurv : ∀ z : E, ‖z‖ < B → ∀ v w : TangentSpace 𝓘(ℝ, E) z,
      gExt.inner z
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita gExt) z) v w w) v ≤
        (r ^ 2)⁻¹ * gExt.inner z v v * gExt.inner z w w)
    {z : E} (hzB : ‖z‖ < B) :
    gExt.inner z (Geometry.Operator.gradientFun gExt (coverProfile r) z)
        (Geometry.Operator.gradientFun gExt (coverProfile r) z) ≤
        (16 / r * CutoffProfile.derivBound) ^ 2 ∧
      |Geometry.Operator.laplacian (Geometry.Connection.LeviCivita gExt) gExt
        (coverProfile r) z| ≤
        (64 * Module.finrank ℝ E + 256) * CutoffProfile.derivBound / r ^ 2 := by
  have hD : 0 ≤ CutoffProfile.derivBound := CutoffProfile.derivBound_nonneg
  have hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (coverProfile (E := E) r) :=
    (contDiff_coverProfile hr).contMDiff
  have hconst : 0 ≤ (64 * Module.finrank ℝ E + 256) * CutoffProfile.derivBound / r ^ 2 := by
    positivity
  by_cases hz0 : z = 0
  · subst hz0
    have hev := coverProfile_eventuallyEq_one (E := E) hr
    refine ⟨?_, ?_⟩
    · rw [gradientFun_eq_zero_of_eventuallyEq_const gExt hev, map_zero]
      positivity
    · rw [Geometry.Operator.laplacian_congr_of_eventuallyEq _ gExt hF.contMDiffAt
        contMDiffAt_const hev, Geometry.Operator.laplacian_const, abs_zero]
      exact hconst
  have hz : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hnormd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x : E => ‖x‖) z :=
    ((contMDiffOn_norm_compl_zero z hz0).contMDiffAt
      (isOpen_compl_singleton.mem_nhds hz0)).mdifferentiableAt (by simp)
  have hgradF : Geometry.Operator.gradientFun gExt (coverProfile r) z =
      deriv (radialProfile r) ‖z‖ •
        Geometry.Operator.gradientFun gExt (fun x : E => ‖x‖) z :=
    Geometry.Operator.gradientFun_comp gExt (differentiable_radialProfile r ‖z‖) hnormd
  have hgrad1 := inner_gradientFun_norm_le_one_of_pullback_extension g p gExt hdom hmetric hz0
    hzB.le
  have hgrad0 := metric_inner_self_nonneg gExt z
    (Geometry.Operator.gradientFun gExt (fun x : E => ‖x‖) z)
  have hd1 := abs_deriv_radialProfile_le hr ‖z‖
  have hd2 := abs_deriv_deriv_radialProfile_le hr ‖z‖
  refine ⟨?_, ?_⟩
  · rw [hgradF, SmoothRiemannianMetric.metric_inner_smul_self]
    calc deriv (radialProfile r) ‖z‖ ^ 2 *
          gExt.inner z (Geometry.Operator.gradientFun gExt (fun x : E => ‖x‖) z)
            (Geometry.Operator.gradientFun gExt (fun x : E => ‖x‖) z) ≤
        deriv (radialProfile r) ‖z‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hgrad1 (sq_nonneg _)
      _ ≤ (16 / r * CutoffProfile.derivBound) ^ 2 := by
          rw [mul_one, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
  · have hchain := Geometry.Operator.laplacian_comp_at
      (Geometry.Connection.LeviCivita gExt) gExt (phi := radialProfile r)
      (f := fun x : E => ‖x‖) (x := z) (differentiable_radialProfile r)
      (differentiableAt_deriv_radialProfile r ‖z‖)
      (Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hz0) fun y hy =>
        ((contMDiffOn_norm_compl_zero y hy).contMDiffAt
          (isOpen_compl_singleton.mem_nhds hy)).mdifferentiableAt (by simp))
      (Geometry.Operator.gradientFun_mdiffOn gExt isOpen_compl_singleton
        contMDiffOn_norm_compl_zero hz0)
    change Geometry.Operator.laplacian (Geometry.Connection.LeviCivita gExt) gExt
      (fun x : E => radialProfile r ‖x‖) z = _ at hchain
    change |Geometry.Operator.laplacian (Geometry.Connection.LeviCivita gExt) gExt
      (fun x : E => radialProfile r ‖x‖) z| ≤ _
    rw [hchain]
    by_cases hband : ‖z‖ ≤ 3 * r / 8 ∨ 7 * r / 16 ≤ ‖z‖
    · obtain ⟨h1, h2⟩ := deriv_radialProfile_eq_zero hr hband
      rw [h1, h2, zero_mul, zero_mul, add_zero, abs_zero]
      exact hconst
    · push Not at hband
      obtain ⟨hlow, hhigh⟩ := hband
      have hK : -(r ^ 2)⁻¹ ≤ 0 := neg_nonpos.2 (inv_nonneg.2 (sq_nonneg r))
      have hsqrt : Real.sqrt (-(-(r ^ 2)⁻¹)) = 1 / r := by
        rw [neg_neg, Real.sqrt_inv, Real.sqrt_sq hr.le, one_div]
      have hup := laplacian_norm_le_of_pullback_extension g p gExt hcomplete hK hdom hmetric
        hsec hz0 hzB
      rw [hsqrt] at hup
      have hsmall : (r ^ 2)⁻¹ * ‖z‖ ^ 2 < (Real.pi / 2) ^ 2 := by
        have hlt : ‖z‖ / r < Real.pi / 2 := by
          rw [div_lt_iff₀ hr]
          nlinarith [Real.pi_gt_three]
        have hsq : (‖z‖ / r) ^ 2 < (Real.pi / 2) ^ 2 :=
          pow_lt_pow_left₀ hlt (div_nonneg hz.le hr.le) (by norm_num)
        calc (r ^ 2)⁻¹ * ‖z‖ ^ 2 = (‖z‖ / r) ^ 2 := by rw [div_pow]; ring
          _ < _ := hsq
      have hlo := neg_inv_norm_le_laplacian_norm_of_pullback_extension g p gExt hcomplete
        hdom hmetric hcurv hz0 hzB hsmall
      set L := Geometry.Operator.laplacian (Geometry.Connection.LeviCivita gExt) gExt
        (fun x : E => ‖x‖) z
      set n : ℝ := (Module.finrank ℝ E : ℝ)
      have hn : 1 ≤ n := by
        have := NeZero.pos (Module.finrank ℝ E)
        exact Nat.one_le_cast.2 this
      have hinvz : 1 / ‖z‖ ≤ 8 / (3 * r) := by
        rw [div_le_div_iff₀ hz (by positivity)]
        linarith
      have hLabs : |L| ≤ 4 * n / r := by
        have h4 : n * (1 / ‖z‖ + 1 / r) ≤ 4 * n / r := by
          have : n * (1 / ‖z‖ + 1 / r) ≤ n * (8 / (3 * r) + 1 / r) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          refine this.trans ?_
          rw [show n * (8 / (3 * r) + 1 / r) = 11 / 3 * n / r by field_simp; ring]
          exact div_le_div_of_nonneg_right (by nlinarith) hr.le
        rw [abs_le]
        constructor
        · have : 1 / ‖z‖ ≤ n * (1 / ‖z‖ + 1 / r) := by
            have h0 : 0 ≤ 1 / r := by positivity
            have h1 : 0 ≤ 1 / ‖z‖ := by positivity
            nlinarith
          linarith
        · linarith
      calc |deriv (radialProfile r) ‖z‖ * L +
            deriv (deriv (radialProfile r)) ‖z‖ *
              gExt.inner z (Geometry.Operator.gradientFun gExt (fun x : E => ‖x‖) z)
                (Geometry.Operator.gradientFun gExt (fun x : E => ‖x‖) z)| ≤
            |deriv (radialProfile r) ‖z‖| * |L| +
              |deriv (deriv (radialProfile r)) ‖z‖| *
                |gExt.inner z (Geometry.Operator.gradientFun gExt (fun x : E => ‖x‖) z)
                  (Geometry.Operator.gradientFun gExt (fun x : E => ‖x‖) z)| := by
            rw [← abs_mul, ← abs_mul]
            exact abs_add_le _ _
        _ ≤ (16 / r * CutoffProfile.derivBound) * (4 * n / r) +
              ((16 / r) ^ 2 * CutoffProfile.derivBound) * 1 := by
            rw [abs_of_nonneg hgrad0]
            exact add_le_add (mul_le_mul hd1 hLabs (abs_nonneg _) (by positivity))
              (mul_le_mul hd2 hgrad1 hgrad0 (by positivity))
        _ = (64 * n + 256) * CutoffProfile.derivBound / r ^ 2 := by
            field_simp
            ring

end ProfileBounds

section Assembly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M]
  [SigmaCompactSpace M] in
/-- The triangle inequality for the pointwise norm of a finite sum of tangent vectors. -/
theorem sqrt_inner_finset_sum_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) {ι : Type*}
    (s : Finset ι) (v : ι → TangentSpace 𝓘(ℝ, E) x) :
    Real.sqrt (g.inner x (∑ i ∈ s, v i) (∑ i ∈ s, v i)) ≤
      ∑ i ∈ s, Real.sqrt (g.inner x (v i) (v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (SmoothRiemannianMetric.gNorm_add_le g x _ _).trans (add_le_add le_rfl ih)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
/-- The standing hypotheses at radius `2r` give those of Lemma C at radius `3r/2`. -/
theorem isCompact_closure_ball_of_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    {ρ ρ' : ℝ} (hρ : ρ ≤ ρ')
    (hcpt : IsCompact (closure {y | riemannianEDistOf g p y < ENNReal.ofReal ρ'})) :
    IsCompact (closure {y | riemannianEDistOf g p y < ENNReal.ofReal ρ}) :=
  hcpt.of_isClosed_subset isClosed_closure
    (closure_mono fun _ hy => (show riemannianEDistOf g p _ < _ from hy).trans_le
      (ENNReal.ofReal_le_ofReal hρ))

/-- **Derivative bounds for the cover sum.** Let the closure of `B(p, 2r)` be compact and
`|Rm| ≤ r⁻²` on `B(p, 2r)`. For the cover sum `A` of the cover profile over `B(0, 3r/2)`, at
every point `|∇A| ≤ N₀ · 16 D / r` and `|ΔA| ≤ N₀ (64 n + 256) D / r²`, where
`N₀ = #(π⁻¹ p ∩ B(0, r))`. -/
theorem coverSum_derivative_bounds (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M) {r : ℝ}
    (hr : 0 < r)
    (hcpt : IsCompact (closure {y | riemannianEDistOf g p y < ENNReal.ofReal (2 * r)}))
    (hRm : ∀ y, riemannianEDistOf g p y < ENNReal.ofReal (2 * r) →
      CheegerGromovCompactness.curvDerivNorm 0 g y ≤ (r ^ 2)⁻¹) (y₀ : M) :
    Real.sqrt (g.inner y₀
        (Geometry.Operator.gradientFun g (coverSum g p (3 / 2 * r) (coverProfile r)) y₀)
        (Geometry.Operator.gradientFun g (coverSum g p (3 / 2 * r) (coverProfile r)) y₀)) ≤
        ((fiberCount g p p r).toNat : ℝ) * (16 / r * CutoffProfile.derivBound) ∧
      |Geometry.Operator.laplacian (Geometry.Connection.LeviCivita g) g
          (coverSum g p (3 / 2 * r) (coverProfile r)) y₀| ≤
        ((fiberCount g p p r).toNat : ℝ) *
          ((64 * Module.finrank ℝ E + 256) * CutoffProfile.derivBound / r ^ 2) := by
  classical
  set R : ℝ := 3 / 2 * r with hR_def
  set b : ℝ := 7 * r / 16 with hb_def
  have hb0 : 0 ≤ b := by positivity
  have hbR : b < R := by rw [hb_def, hR_def]; linarith
  have hRπ : R < Real.pi / 2 * r := by
    rw [hR_def]
    nlinarith [Real.pi_gt_three]
  have hcptR := isCompact_closure_ball_of_le g p (by rw [hR_def]; linarith : R ≤ 2 * r) hcpt
  have hRmR : ∀ y, riemannianEDistOf g p y < ENNReal.ofReal R →
      CheegerGromovCompactness.curvDerivNorm 0 g y ≤ (r ^ 2)⁻¹ := fun y hy =>
    hRm y (hy.trans_le (ENNReal.ofReal_le_ofReal (by rw [hR_def]; linarith)))
  have hloc := isLocalDiffeomorphOn_framedExpMap_of_curvDerivNorm_le g p hr hRπ hcptR hRmR
  have hdomR : ∀ z ∈ Metric.ball (0 : E) R, normalFrame g p z ∈ expDomain g p := fun z hz =>
    normalFrame_mem_expDomain_of_isCompact g p hcptR
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  -- a complete pullback extension around the support of the profile
  obtain ⟨gExt, hcomplete, B₁, hbB₁, hB₁R, hmetric⟩ :=
    exists_complete_pullback_extension g p hb0 hbR hloc
  have hdom₁ : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B₁) (expDomain g p) :=
    fun z hz => hdomR z (Metric.closedBall_subset_ball hB₁R hz)
  have hcurvExt : ∀ z : E, ‖z‖ < B₁ →
      CheegerGromovCompactness.curvDerivNorm 0 gExt z ≤ (r ^ 2)⁻¹ := by
    intro z hz
    rw [curvDerivNorm_pullback_extension_eq g p gExt hB₁R.le hloc hmetric hz 0]
    apply hRmR
    have hzR : z ∈ Metric.ball (0 : E) R := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hz.trans hB₁R
    exact (riemannianEDistOf_framedExpMap_le g p (hdomR z hzR)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (hb0.trans_lt hbR)).2
        (by simpa only [Metric.mem_ball, dist_zero_right] using hzR))
  have hsec : ∀ z : E, ‖z‖ < B₁ → SectionalBoundedBelowAt gExt z (-(r ^ 2)⁻¹) :=
    fun z hz => sectionalBoundedBelowAt_neg_of_curvDerivNorm_le gExt z
      (inv_nonneg.2 (sq_nonneg r)) (hcurvExt z hz)
  have hcurv : ∀ z : E, ‖z‖ < B₁ → ∀ v w : TangentSpace 𝓘(ℝ, E) z,
      gExt.inner z
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita gExt) z) v w w) v ≤
        (r ^ 2)⁻¹ * gExt.inner z v v * gExt.inner z w w :=
    fun z hz v w => inner_riemannOp_le_of_curvDerivNorm_le gExt z (hcurvExt z hz) v w
  -- the local sheet form of the cover sum at `y₀`
  have hFsupp := support_coverProfile_subset (E := E) hr
  have hFs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (coverProfile (E := E) r) :=
    (contDiff_coverProfile hr).contMDiff
  obtain ⟨Z, Φ, W, hW, hy₀W, hZ, hrep⟩ := exists_coverSum_eq_sum_sheets g p hb0 hbR hloc y₀
  set A : M → ℝ := coverSum g p R (coverProfile r) with hA_def
  have hAsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ A :=
    contMDiff_coverSum g p hb0 hbR hloc (contDiff_coverProfile hr) hFsupp
  let h : E → M → ℝ := fun z y => coverProfile r ((Φ z).symm y)
  have hhs : ∀ z ∈ Z, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (h z) (Φ z).target := fun z _ =>
    hFs.comp_contMDiffOn (Φ z).contMDiffOn_invFun
  have hy₀T : ∀ z ∈ Z, y₀ ∈ (Φ z).target := fun z hz => (hZ z hz).2.2.2.2.2 hy₀W
  have hhat : ∀ z ∈ Z, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (h z) y₀ := fun z hz =>
    (hhs z hz y₀ (hy₀T z hz)).contMDiffAt ((Φ z).open_target.mem_nhds (hy₀T z hz))
  have hsum_eq : A =ᶠ[𝓝 y₀] ∑ z ∈ Z, h z :=
    Filter.eventually_of_mem (hW.mem_nhds hy₀W) fun y hy => by
      rw [Finset.sum_apply]
      exact hrep _ hFsupp y hy
  have hsum_smooth : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (∑ z ∈ Z, h z) y₀ := by
    have : (∑ z ∈ Z, h z) = fun y => ∑ z ∈ Z, h z y := by
      funext y
      exact Finset.sum_apply y Z h
    rw [this]
    exact contMDiffAt_finsetSum fun z hz => hhat z hz
  -- each sheet term on the cover
  have hy₀π : ∀ z ∈ Z, framedExpMap g p z = y₀ := fun z hz => (hZ z hz).2.1
  have hzB₁ : ∀ z ∈ Z, ‖z‖ < B₁ := fun z hz => by
    have := (hZ z hz).1
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans_lt hbB₁
  have hcomp_eq : ∀ z ∈ Z, (h z ∘ framedExpMap g p) =ᶠ[𝓝 z] coverProfile r := by
    intro z hz
    filter_upwards [(Φ z).open_source.mem_nhds (hZ z hz).2.2.1] with x hx
    change coverProfile r ((Φ z).symm (framedExpMap g p x)) = coverProfile r x
    rw [(hZ z hz).2.2.2.2.1 hx]
    exact congrArg (coverProfile r) ((Φ z).left_inv hx)
  have hcompat : ∀ z ∈ Z, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (h z ∘ framedExpMap g p) z :=
    fun z hz => hFs.contMDiffAt.congr_of_eventuallyEq (hcomp_eq z hz)
  have hbounds := fun z (hz : z ∈ Z) => coverProfile_bounds_of_pullback_extension g p gExt
    hcomplete hr hdom₁ hmetric hsec hcurv (hzB₁ z hz)
  -- the number of sheets is at most `N₀`
  have hcard : (Z.card : ℝ) ≤ ((fiberCount g p p r).toNat : ℝ) := by
    rcases Z.eq_empty_or_nonempty with hZe | ⟨z₀, hz₀⟩
    · rw [hZe, Finset.card_empty, Nat.cast_zero]
      exact Nat.cast_nonneg _
    have hfin : fiberCount g p p r < ⊤ :=
      fiberCount_lt_top g p p (by rw [hR_def]; linarith : r < R) hloc
    have hdist : riemannianEDistOf g p y₀ < ENNReal.ofReal (15 * r / 32) := by
      rw [← hy₀π z₀ hz₀]
      have hz₀b : ‖z₀‖ ≤ b := by
        have := (hZ z₀ hz₀).1
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      exact (riemannianEDistOf_framedExpMap_le g p (hdomR z₀ (Metric.closedBall_subset_ball hbR
        (hZ z₀ hz₀).1))).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
          (by rw [hb_def] at hz₀b; linarith))
    have hF2 := fiberCount_le_fiberCount_center_of_dist_lt g (ρ := 15 * r / 32) hdist
      (by rw [hR_def]; linarith) hdomR hloc
    have hsub : (Z : Set E) ⊆
        {z : E | z ∈ Metric.ball (0 : E) (15 * r / 32) ∧ framedExpMap g p z = y₀} :=
      fun z hz => ⟨Metric.closedBall_subset_ball (by rw [hb_def]; linarith) (hZ z hz).1,
        hy₀π z hz⟩
    have hle : (Z.card : ℕ∞) ≤ fiberCount g p p r := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact (Set.encard_le_encard hsub).trans (hF2.trans
        (fiberCount_mono g p p (by linarith : 15 * r / 32 + 15 * r / 32 ≤ r)))
    have hle' : Z.card ≤ (fiberCount g p p r).toNat := by
      have h1 := ENat.toNat_le_toNat hle hfin.ne
      rwa [ENat.toNat_natCast] at h1
    exact_mod_cast hle'
  refine ⟨?_, ?_⟩
  · -- the gradient
    have hgradA : Geometry.Operator.gradientFun g A y₀ =
        ∑ z ∈ Z, Geometry.Operator.gradientFun g (h z) y₀ := by
      rw [gradientFun_congr_of_eventuallyEq g (hAsmooth.mdifferentiable (by simp) y₀)
        (hsum_smooth.mdifferentiableAt (by simp)) hsum_eq]
      exact Geometry.Operator.gradientFun_sum g Z fun z hz =>
        (hhat z hz).mdifferentiableAt (by simp)
    rw [hgradA]
    refine (sqrt_inner_finset_sum_le g y₀ Z _).trans ?_
    calc ∑ z ∈ Z, Real.sqrt (g.inner y₀ (Geometry.Operator.gradientFun g (h z) y₀)
          (Geometry.Operator.gradientFun g (h z) y₀)) ≤
        ∑ _z ∈ Z, 16 / r * CutoffProfile.derivBound := by
          refine Finset.sum_le_sum fun z hz => ?_
          have htr := inner_gradientFun_le_of_pullback_extension g p gExt hB₁R.le hloc hmetric
            (hzB₁ z hz) (h := h z) (by rw [hy₀π z hz]; exact
              (hhat z hz).mdifferentiableAt (by simp))
          rw [hy₀π z hz, gradientFun_congr_of_eventuallyEq gExt
            ((hcompat z hz).mdifferentiableAt (by simp))
            (hFs.mdifferentiable (by simp) z) (hcomp_eq z hz)] at htr
          rw [← Real.sqrt_sq (mul_nonneg (by positivity) CutoffProfile.derivBound_nonneg :
            (0 : ℝ) ≤ 16 / r * CutoffProfile.derivBound)]
          exact Real.sqrt_le_sqrt (htr.trans (hbounds z hz).1)
      _ = Z.card * (16 / r * CutoffProfile.derivBound) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (by positivity) CutoffProfile.derivBound_nonneg)
  · -- the Laplacian
    have hlapA : Geometry.Operator.laplacian (Geometry.Connection.LeviCivita g) g A y₀ =
        ∑ z ∈ Z, Geometry.Operator.laplacian (Geometry.Connection.LeviCivita g) g (h z) y₀ := by
      rw [Geometry.Operator.laplacian_congr_of_eventuallyEq _ g hAsmooth.contMDiffAt
        hsum_smooth hsum_eq]
      have hfun : (∑ z ∈ Z, h z) = fun y => ∑ z ∈ Z, h z y := by
        funext y
        exact Finset.sum_apply y Z h
      rw [hfun]
      refine Geometry.Operator.laplacian_finset_sum_at _ g Z (fun z hz => ?_) (fun z hz => ?_)
      · filter_upwards [(Φ z).open_target.mem_nhds (hy₀T z hz)] with y hy
        exact ((hhs z hz y hy).contMDiffAt ((Φ z).open_target.mem_nhds hy)).mdifferentiableAt
          (by simp)
      · exact Geometry.Operator.gradientFun_mdiffOn g (Φ z).open_target (hhs z hz) (hy₀T z hz)
    rw [hlapA]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ z ∈ Z, |Geometry.Operator.laplacian (Geometry.Connection.LeviCivita g) g (h z) y₀| ≤
        ∑ _z ∈ Z, (64 * Module.finrank ℝ E + 256) * CutoffProfile.derivBound / r ^ 2 := by
          refine Finset.sum_le_sum fun z hz => ?_
          have htr := laplacian_eq_laplacian_comp_of_pullback_extension g p gExt hB₁R.le hloc
            hmetric (hzB₁ z hz) (Φ z).open_target (by rw [hy₀π z hz]; exact hy₀T z hz)
            (hhs z hz)
          rw [hy₀π z hz, Geometry.Operator.laplacian_congr_of_eventuallyEq _ gExt (hcompat z hz)
            hFs.contMDiffAt (hcomp_eq z hz)] at htr
          rw [htr]
          exact (hbounds z hz).2
      _ = Z.card * ((64 * Module.finrank ℝ E + 256) * CutoffProfile.derivBound / r ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard
          (div_nonneg (mul_nonneg (by positivity) CutoffProfile.derivBound_nonneg)
            (by positivity))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- Coercion of a finite fibre count to `ℝ≥0∞`. -/
theorem fiberCount_toENNReal_eq (k : ℕ∞) (hk : k < ⊤) : (k : ℝ≥0∞) = ENNReal.ofReal k.toNat := by
  rw [← ENat.natCast_toNat hk.ne]
  simp

end Assembly

section Theorem

universe u

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **Theorem W0 for a single metric (CP-G2a): the chart cutoff with collapse allowed.** There is
`C = C(n) > 0` such that for every Riemannian manifold `(M, g)` modelled on `E` (not assumed
complete, compact or connected), every `p ∈ M` and every `r > 0` such that the closure of
`B(p, 2r)` is compact and `|Rm| ≤ r⁻²` on `B(p, 2r)`, there is a smooth `w : M → [0, 1]` with
`w = 1` on `B(p, r/4)`, `tsupport w ⊆ B(p, r/2)`, `|∇w| ≤ C/r`, `|Δw| ≤ C/r²` and `Δw = 0` on
`B(p, r/4)`. No injectivity radius or noncollapsing is assumed (Cheeger–Gromov 1991,
Lemma 5.3). -/
theorem exists_metricCutoff_of_curvature_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M) {r : ℝ},
      0 < r →
      IsCompact (closure {y | riemannianEDistOf g p y < ENNReal.ofReal (2 * r)}) →
      (∀ y, riemannianEDistOf g p y < ENNReal.ofReal (2 * r) →
        CheegerGromovCompactness.curvDerivNorm 0 g y ≤ (r ^ 2)⁻¹) →
      ∃ w : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ y, w y ∈ Icc (0 : ℝ) 1) ∧
        (∀ y, riemannianEDistOf g p y < ENNReal.ofReal (r / 4) → w y = 1) ∧
        tsupport w ⊆ {y | riemannianEDistOf g p y < ENNReal.ofReal (r / 2)} ∧
        ∀ y, Real.sqrt (g.inner y (Geometry.Operator.gradientFun g w y)
            (Geometry.Operator.gradientFun g w y)) ≤ C / r ∧
          |Geometry.Operator.laplacian (Geometry.Connection.LeviCivita g) g w y| ≤ C / r ^ 2 ∧
          (Geometry.Operator.laplacian (Geometry.Connection.LeviCivita g) g w y ≠ 0 →
            ENNReal.ofReal (r / 4) ≤ riemannianEDistOf g p y) := by
  set n : ℕ := Module.finrank ℝ E with hn_def
  set D : ℝ := CutoffProfile.derivBound with hD_def
  have hD : 0 ≤ D := CutoffProfile.derivBound_nonneg
  set DW : ℝ := 17 ^ n * Real.exp (((n - 1 : ℕ) : ℝ) * (17 / 16)) with hDW_def
  have hDW : 0 < DW := by positivity
  set κ₀ : ℝ := 4 * DW with hκ₀_def
  have hκ₀ : 0 < κ₀ := by positivity
  set CΔ : ℝ := (64 * n + 256) * D with hCΔ_def
  have hCΔ : 0 ≤ CΔ := mul_nonneg (by positivity) hD
  refine ⟨κ₀ * (16 * D) * D + κ₀ * D * CΔ + κ₀ ^ 2 * D * (16 * D) ^ 2 + 1, by positivity, ?_⟩
  intro M _ _ _ _ _ g p r hr hcpt hRm
  -- standing data at radius `R = 3r/2`
  set R : ℝ := 3 / 2 * r with hR_def
  have hRπ : R < Real.pi / 2 * r := by
    rw [hR_def]
    nlinarith [Real.pi_gt_three]
  have hcptR := isCompact_closure_ball_of_le g p (by rw [hR_def]; linarith : R ≤ 2 * r) hcpt
  have hRmR : ∀ y, riemannianEDistOf g p y < ENNReal.ofReal R →
      CheegerGromovCompactness.curvDerivNorm 0 g y ≤ (r ^ 2)⁻¹ := fun y hy =>
    hRm y (hy.trans_le (ENNReal.ofReal_le_ofReal (by rw [hR_def]; linarith)))
  have hloc := isLocalDiffeomorphOn_framedExpMap_of_curvDerivNorm_le g p hr hRπ hcptR hRmR
  have hdomR : ∀ z ∈ Metric.ball (0 : E) R, normalFrame g p z ∈ expDomain g p := fun z hz =>
    normalFrame_mem_expDomain_of_isCompact g p hcptR
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  -- the normalization `N₀`
  have hN₀fin : fiberCount g p p r < ⊤ :=
    fiberCount_lt_top g p p (by rw [hR_def]; linarith : r < R) hloc
  set N : ℝ := ((fiberCount g p p r).toNat : ℝ) with hN_def
  have hN1 : 1 ≤ N := by
    have h1 := one_le_fiberCount_self g p hr
    have h2 : 1 ≤ (fiberCount g p p r).toNat := by
      have := ENat.toNat_le_toNat h1 hN₀fin.ne
      simpa using this
    rw [hN_def]
    exact Nat.one_le_cast.2 h2
  have hN : 0 < N := one_pos.trans_le hN1
  -- the cover sum and the cutoff
  set A : M → ℝ := coverSum g p R (coverProfile r) with hA_def
  have hFsupp := support_coverProfile_subset (E := E) hr
  have hb0 : (0 : ℝ) ≤ 7 * r / 16 := by positivity
  have hbR : 7 * r / 16 < R := by rw [hR_def]; linarith
  have hAsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ A :=
    contMDiff_coverSum g p hb0 hbR hloc (contDiff_coverProfile hr) hFsupp
  set κ : ℝ := κ₀ / N with hκ_def
  have hκ : 0 < κ := div_pos hκ₀ hN
  have hw1 : ∀ y, riemannianEDistOf g p y < ENNReal.ofReal (r / 4) →
      (stepProfile κ ∘ A) y = 1 := by
    intro y hy
    have hD' := fiberCount_le_doublingConst_mul_fiberCount g p hr hRπ
      (by rw [hR_def]; linarith : 17 / 16 * r < R) hcptR hRmR hy
    have hfin' : fiberCount g p y (15 * r / 32) < ⊤ :=
      fiberCount_lt_top g p y (by rw [hR_def]; linarith : 15 * r / 32 < R) hloc
    have hV1 := fiberCount_le_ofReal_coverSum g p y (R := R) (a := 3 * r / 8)
      (b := 7 * r / 16) (b' := 15 * r / 32) (by rw [hR_def]; linarith) (by linarith)
      (fun z => (coverProfile_mem_Icc r z).1)
      (fun z hz => coverProfile_eq_one hr (by
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact hz.le)) hFsupp hfin'
    have hchain : (fiberCount g p p r : ℝ≥0∞) ≤ ENNReal.ofReal (DW * A y) := by
      rw [ENNReal.ofReal_mul hDW.le]
      exact hD'.trans (mul_le_mul_right hV1 _)
    rw [fiberCount_toENNReal_eq _ hN₀fin] at hchain
    have hNA : N ≤ DW * A y := by
      rcases (ENNReal.ofReal_le_ofReal_iff' (p := N) (q := DW * A y)).1 hchain with h | h
      · exact h
      · exact absurd h (not_le.2 hN)
    apply stepProfile_eq_one
    rw [hκ_def, hκ₀_def, div_mul_eq_mul_div, le_div_iff₀ hN]
    nlinarith
  refine ⟨stepProfile κ ∘ A, (contDiff_stepProfile κ).contMDiff.comp hAsmooth,
    fun y => stepProfile_mem_Icc κ (A y), hw1, ?_, ?_⟩
  · -- the support
    refine (tsupport_comp_subset (stepProfile_zero κ) A).trans ?_
    refine (tsupport_coverSum_subset g p hdomR hFsupp).trans fun y hy => ?_
    exact (show riemannianEDistOf g p y ≤ ENNReal.ofReal (7 * r / 16) from hy).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  · -- the derivative bounds
    intro y
    obtain ⟨hgA, hlA⟩ := coverSum_derivative_bounds g p hr hcpt hRm y
    change Real.sqrt (g.inner y (Geometry.Operator.gradientFun g A y)
      (Geometry.Operator.gradientFun g A y)) ≤ N * (16 / r * D) at hgA
    change |Geometry.Operator.laplacian (Geometry.Connection.LeviCivita g) g A y| ≤
      N * ((64 * n + 256) * D / r ^ 2) at hlA
    have hAd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) A y := hAsmooth.mdifferentiable (by simp) y
    have hgradw : Geometry.Operator.gradientFun g (stepProfile κ ∘ A) y =
        deriv (stepProfile κ) (A y) • Geometry.Operator.gradientFun g A y :=
      Geometry.Operator.gradientFun_comp g ((contDiff_stepProfile κ).differentiable
        (by simp) _) hAd
    set GA := Geometry.Operator.gradientFun g A y with hGA
    have hGA0 : 0 ≤ g.inner y GA GA := metric_inner_self_nonneg g y GA
    have hd1 := abs_deriv_stepProfile_le hκ.le (A y)
    have hd2 := abs_deriv_deriv_stepProfile_le κ (A y)
    have hgA' : g.inner y GA GA ≤ (N * (16 / r * D)) ^ 2 := by
      rw [← Real.sq_sqrt hGA0]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hgA 2
    have hκN : κ * N = κ₀ := by rw [hκ_def]; field_simp
    refine ⟨?_, ?_, ?_⟩
    · rw [hgradw, SmoothRiemannianMetric.metric_inner_smul_self, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq_eq_abs]
      calc |deriv (stepProfile κ) (A y)| * Real.sqrt (g.inner y GA GA) ≤
            (κ * D) * (N * (16 / r * D)) :=
            mul_le_mul hd1 hgA (Real.sqrt_nonneg _) (mul_nonneg hκ.le hD)
        _ = κ₀ * (16 * D) * D / r := by
            rw [← hκN]
            field_simp
        _ ≤ _ := by
            apply div_le_div_of_nonneg_right _ hr.le
            have : 0 ≤ κ₀ * D * CΔ + κ₀ ^ 2 * D * (16 * D) ^ 2 := by positivity
            linarith
    · have hchain := Geometry.Operator.laplacian_comp_at
        (Geometry.Connection.LeviCivita g) g (phi := stepProfile κ) (f := A) (x := y)
        ((contDiff_stepProfile κ).differentiable (by simp))
        (differentiableAt_deriv_stepProfile κ (A y))
        (Filter.Eventually.of_forall fun z => hAsmooth.mdifferentiable (by simp) z)
        (Geometry.Operator.gradientFun_mdiffAt g hAsmooth y)
      change Geometry.Operator.laplacian (Geometry.Connection.LeviCivita g) g
        (fun z => stepProfile κ (A z)) y = _ at hchain
      change |Geometry.Operator.laplacian (Geometry.Connection.LeviCivita g) g
        (fun z => stepProfile κ (A z)) y| ≤ _
      rw [hchain]
      set LA := Geometry.Operator.laplacian (Geometry.Connection.LeviCivita g) g A y
      calc |deriv (stepProfile κ) (A y) * LA + deriv (deriv (stepProfile κ)) (A y) *
            g.inner y GA GA| ≤
            |deriv (stepProfile κ) (A y)| * |LA| +
              |deriv (deriv (stepProfile κ)) (A y)| * |g.inner y GA GA| := by
            rw [← abs_mul, ← abs_mul]
            exact abs_add_le _ _
        _ ≤ (κ * D) * (N * ((64 * n + 256) * D / r ^ 2)) +
              (κ ^ 2 * D) * (N * (16 / r * D)) ^ 2 := by
            rw [abs_of_nonneg hGA0]
            exact add_le_add (mul_le_mul hd1 hlA (abs_nonneg _) (mul_nonneg hκ.le hD))
              (mul_le_mul hd2 hgA' hGA0 (mul_nonneg (sq_nonneg _) hD))
        _ = (κ₀ * D * CΔ + κ₀ ^ 2 * D * (16 * D) ^ 2) / r ^ 2 := by
            rw [← hκN, hCΔ_def]
            field_simp
        _ ≤ _ := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            have : 0 ≤ κ₀ * (16 * D) * D := by positivity
            linarith
    · -- `Δw = 0` on `B(p, r/4)`
      intro hne
      by_contra hlt
      apply hne
      have hopen : IsOpen {z | riemannianEDistOf g p z < ENNReal.ofReal (r / 4)} :=
        isOpen_lt (continuous_riemannianEDist g p) continuous_const
      have hev : (stepProfile κ ∘ A) =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds (not_le.1 hlt)) fun z hz => hw1 z hz
      rw [Geometry.Operator.laplacian_congr_of_eventuallyEq _ g
        ((contDiff_stepProfile κ).contMDiff.comp hAsmooth).contMDiffAt contMDiffAt_const hev,
        Geometry.Operator.laplacian_const]

end Theorem


end RicciFlow.Geometry.ChartCutoff
