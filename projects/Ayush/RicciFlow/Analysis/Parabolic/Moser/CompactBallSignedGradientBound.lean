/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.CompactBallGradientMeanValue
import RicciFlow.Analysis.Parabolic.Hamilton.PotentialGradient
import RicciFlow.Analysis.Integration.Measure.MovingCylinderLintegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A scale-invariant pointwise gradient bound for signed solutions on a compact ball

A local pointwise bound for `|∇u|²` at the top point `(b, o)` of a cylinder
`[b - 8r², b] × B_q(o, 4r)`, where `u` is a **signed** solution of the heat equation with
potential `∂_t u = Δ_{g_t} u - V u` along an evolving metric, with `|u| ≤ A` and `|V| ≤ Q` on
the cylinder. It is the signed, compact-ball, connectedness-free and scale-invariant analogue of
Peng Lu's `RicciFlow.Analysis.Parabolic.local_potential_gradient_bound` (which needs `u ≥ 0`,
completeness of `q` and `PreconnectedSpace M`).

## Ingredients (composition only, no new analytic engine)

* **Energy.** `CompactBall.bounded_subsolution_ball_gradient_energy_le` needs a nonnegative
  subsolution on the whole manifold. It is applied to `rampAbove A (3A + u)`, where `rampAbove A`
  is a smooth nonnegative function equal to the identity on `[A, ∞)`; on the closed ball, where
  `3A + u ≥ 2A`, this function is `3A + u`, a subsolution with reaction coefficient `Q`, and its
  gradient is `∇u`.
* **Pointwise evolution with a weighted Young inequality.** The exact evolution identity
  `RicciFlow.Analysis.Parabolic.potential_gradient_norm_evolution` gives
  `∂_t|∇u|² - Δ|∇u|² ≤ (2K + 2Q + ε⁻¹)|∇u|² + ε G A²` for every `ε > 0`
  (`potential_gradient_norm_evolution_weighted_le`). Peng Lu's
  `potential_gradient_norm_evolution_le` is the case `ε = 1`, which is not scale invariant. Here
  `ε = r²`.
* **Mean value.** `CompactBall.geometric_local_mean_value` is applied to `r⁴ G A² + |∇u|²`, a
  subsolution of `(∂_t - Δ) w ≤ C w` with the constant potential `C = 2K + 2Q + r⁻²`. The
  mean-value constant then depends only on the dimensionless products `κr²`, `θr²`, `Kr²`, `Qr²`.
* **Conversion.** `Integration.Measure.moving_cylinder_lintegral_add_const_le` turns the real
  energy bound into the nonnegative extended integral of the mean value.

## Main results

* `rampAbove`: the smooth ramp; `potential_gradient_norm_evolution_weighted_le`.
* `signed_potential_gradient_bound`: the pointwise bound.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.Energy
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Analysis.Parabolic.CompactBall

section Ramp

/-- A smooth ramp: `rampAbove A z = z · smoothTransition (2z/A - 1)`. For `A > 0` it is smooth,
nonnegative, and equal to `z` for `z ≥ A`. -/
def rampAbove (A z : ℝ) : ℝ := z * Real.smoothTransition (2 * z / A - 1)

/-- The ramp is smooth. -/
theorem contDiff_rampAbove (A : ℝ) : ContDiff ℝ ∞ (rampAbove A) := by
  unfold rampAbove
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const A).sub contDiff_const))

/-- The ramp is nonnegative for `A > 0`. -/
theorem rampAbove_nonneg {A : ℝ} (hA : 0 < A) (z : ℝ) : 0 ≤ rampAbove A z := by
  unfold rampAbove
  rcases le_or_gt 0 z with hz | hz
  · exact mul_nonneg hz (Real.smoothTransition.nonneg _)
  · have h : 2 * z / A - 1 ≤ 0 := by
      have : 2 * z / A < 0 := div_neg_of_neg_of_pos (by linarith) hA
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h, mul_zero]

/-- The ramp is the identity on `[A, ∞)`, for `A > 0`. -/
theorem rampAbove_of_le {A z : ℝ} (hA : 0 < A) (hz : A ≤ z) : rampAbove A z = z := by
  unfold rampAbove
  have h : 1 ≤ 2 * z / A - 1 := by
    have : 2 ≤ 2 * z / A := by rw [le_div_iff₀ hA]; linarith
    linarith
  rw [Real.smoothTransition.one_of_one_le h, mul_one]

/-- Near a point `z > A` the ramp is the identity. -/
theorem rampAbove_eventuallyEq {A z : ℝ} (hA : 0 < A) (hz : A < z) :
    rampAbove A =ᶠ[𝓝 z] id := by
  filter_upwards [Ioi_mem_nhds hz] with w hw
  exact rampAbove_of_le hA (le_of_lt hw)

/-- Near a point `z > A` the derivative of the ramp is `1`. -/
theorem deriv_rampAbove_eventuallyEq {A z : ℝ} (hA : 0 < A) (hz : A < z) :
    deriv (rampAbove A) =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [Ioi_mem_nhds hz] with w hw
  rw [(rampAbove_eventuallyEq hA hw).deriv_eq, deriv_id]

/-- `rampAbove A` has derivative `1` at every `z > A`. -/
theorem deriv_rampAbove {A z : ℝ} (hA : 0 < A) (hz : A < z) : deriv (rampAbove A) z = 1 :=
  (deriv_rampAbove_eventuallyEq hA hz).eq_of_nhds

/-- `rampAbove A` has second derivative `0` at every `z > A`. -/
theorem deriv_deriv_rampAbove {A z : ℝ} (hA : 0 < A) (hz : A < z) :
    deriv (deriv (rampAbove A)) z = 0 := by
  rw [(deriv_rampAbove_eventuallyEq hA hz).deriv_eq, deriv_const]

/-- The derivative of the ramp is differentiable at every `z > A`. -/
theorem differentiableAt_deriv_rampAbove {A z : ℝ} (hA : 0 < A) (hz : A < z) :
    DifferentiableAt ℝ (deriv (rampAbove A)) z :=
  (differentiableAt_const (1 : ℝ)).congr_of_eventuallyEq (deriv_rampAbove_eventuallyEq hA hz)

end Ramp

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
/-- **Gradient-square evolution with a weighted Young inequality.** For a signed solution of
`∂_t u = Δ_{g_t} u - q u` with `|u| ≤ A`, `-Q₀ ≤ q`, `|∇q|² ≤ G` and `S - Ric ≤ κ` on `∇u`
(the metric derivative being `-2S`), for every `ε > 0`,
`∂_t|∇u|² - Δ|∇u|² ≤ (2κ + 2Q₀ + ε⁻¹)|∇u|² + ε G A²`.
The case `ε = 1` is `RicciFlow.Analysis.Parabolic.potential_gradient_norm_evolution_le`; both
come from the exact identity `potential_gradient_norm_evolution`. -/
theorem potential_gradient_norm_evolution_weighted_le
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ) (q : M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (Function.uncurry u) (U ×ˢ univ))
    (hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t)) (hq : MDifferentiable I 𝓘(ℝ, ℝ) q)
    (x : M) (Q : Tensor0SSpace 2 I x)
    (hg : ∀ v w : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x v w) (-2 * Q (vec2 v w)) t)
    (heq : ∀ y : M, HasDerivAt (fun r => u r y)
      (laplacian (metricCov (g t)) (g t) (u t) y - q y * u t y) t)
    {κ Q₀ G A ε : ℝ} (hε : 0 < ε) (hA : |u t x| ≤ A)
    (hcurv : Q (vec2 (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)) -
      metricRicciAt (g t) x
        (vec2 (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)) ≤
      κ * (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x))
    (hqlower : -Q₀ ≤ q x)
    (hqgrad : (g t).inner x (gradientFun (g t) q x) (gradientFun (g t) q x) ≤ G) :
    deriv (fun r => (g r).inner x (gradientFun (g r) (u r) x)
      (gradientFun (g r) (u r) x)) t -
      laplacian (metricCov (g t)) (g t)
        (fun y => (g t).inner y (gradientFun (g t) (u t) y)
          (gradientFun (g t) (u t) y)) x ≤
      (2 * κ + 2 * Q₀ + ε⁻¹) * (g t).inner x
        (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x) + ε * G * A ^ 2 := by
  rw [RicciFlow.Analysis.Parabolic.potential_gradient_norm_evolution hU ht g u q hu hs hq x Q
    hg heq]
  set X := (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x) with hX
  set P := (g t).inner x (gradientFun (g t) q x) (gradientFun (g t) (u t) x) with hP
  set N := (g t).inner x (gradientFun (g t) q x) (gradientFun (g t) q x) with hN
  set w := u t x with hw
  have hH : 0 ≤ X := metric_inner_self_nonneg (g t) x _
  have hHess := normSq0S_nonneg (g t) x 2
    (hessianSec (metricCov (g t)) (metricCov_smooth (g t)) (u t) hs x)
  have hYoung := metric_inner_self_nonneg (g t) x
    ((ε * w) • gradientFun (g t) q x + gradientFun (g t) (u t) x)
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul] at hYoung
  rw [(g t).symm x (gradientFun (g t) (u t) x) (gradientFun (g t) q x)] at hYoung
  rw [← hX, ← hP, ← hN] at hYoung
  have hY2 : -2 * w * P ≤ ε * w ^ 2 * N + ε⁻¹ * X := by
    have h1 : ε * (ε * w ^ 2 * N + ε⁻¹ * X) = ε ^ 2 * w ^ 2 * N + X := by
      field_simp
    have h2 : ε * (-2 * w * P) ≤ ε * (ε * w ^ 2 * N + ε⁻¹ * X) := by
      rw [h1]; nlinarith [hYoung]
    exact le_of_mul_le_mul_left h2 hε
  have hpot := mul_le_mul_of_nonneg_right hqlower hH
  have hsq : w ^ 2 ≤ A ^ 2 := by
    have hh := (sq_le_sq₀ (abs_nonneg w) (le_trans (abs_nonneg _) hA)).mpr hA
    simpa only [sq_abs] using hh
  have hN0 : 0 ≤ N := metric_inner_self_nonneg (g t) x _
  have hforce : ε * w ^ 2 * N ≤ ε * G * A ^ 2 := by
    have h1 : w ^ 2 * N ≤ A ^ 2 * G :=
      mul_le_mul hsq hqgrad hN0 (sq_nonneg A)
    nlinarith
  nlinarith only [hHess, hY2, hpot, hforce, hcurv]

/-- **A scale-invariant pointwise gradient bound for signed solutions on a compact ball.**

Let `u` be a signed solution of `∂_t u = Δ_{g_t} u - v u` on `[b - 8r², b]` (smooth on the
closed slab times `M`), the metric derivative being `-2S`. Assume, on the cylinder over the
closed reference ball `B̄_q(o, 4r)` (compact): `|u| ≤ A` (`A > 0`), `|v| ≤ Q`,
`|½ tr_{g_t} ∂_t g_t| ≤ θ`, `Λ`-comparison of `g_t` with `q`; on the inner cylinder
`[b - 4r², b] × B_q(o, 2r)`: `S - Ric ≤ K` on `∇u`, `|∇v|² ≤ G`; and `Ric_q ≥ -κ` on
`B_q(o, 4r)`, `n ≥ 2`. Then `|∇u|²(b, o)` is at most the explicit bound below, whose constant
`geometricMeanValueConstant n Λ (κr²) (θr²) ((2K + 2Q + r⁻²)r²)` and whose remaining factors
are invariant under parabolic rescaling.

No completeness, compactness of `M`, connectedness or sign of `u` is assumed. -/
theorem signed_potential_gradient_bound
    (q : SmoothRiemannianMetric I M) (hn : 2 ≤ Module.finrank ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (o : M) {r b Λ κ θ K Q G A : ℝ}
    (hr : 0 < r) (hΛ : 1 ≤ Λ) (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (hG : 0 ≤ G) (hA : 0 < A)
    (hcpt : IsCompact (riemannianClosedBallOf q o (4 * r)))
    (hRic : ricciBoundedBelowOn q (riemannianBallOf q o (4 * r)) (-κ))
    (hg : LocallySmoothOn g (Icc (b - 8 * r ^ 2) b))
    (u v : ℝ → M → ℝ) (S : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc (b - 8 * r ^ 2) b ×ˢ univ))
    (hv : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, MDifferentiable I 𝓘(ℝ, ℝ) (v t))
    (hmetric : ∀ t ∈ Ioo (b - 4 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r), ∀ V W : TangentSpace I x,
      HasDerivAt (fun s => (g s).inner x V W) (-2 * S t x (vec2 V W)) t)
    (heq : ∀ t ∈ Ioo (b - 8 * r ^ 2) b, ∀ x,
      HasDerivAt (fun s => u s x)
        (laplacian (metricCov (g t)) (g t) (u t) x - v t x * u t x) t)
    (hbound : ∀ t ∈ Icc (b - 8 * r ^ 2) b,
      ∀ x ∈ riemannianClosedBallOf q o (4 * r), |u t x| ≤ A)
    (hcurv : ∀ t ∈ Ioo (b - 4 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r),
      S t x (vec2 (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)) -
        metricRicciAt (g t) x
          (vec2 (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)) ≤
        K * (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x))
    (hvabs : ∀ t ∈ Ioo (b - 8 * r ^ 2) b,
      ∀ x ∈ riemannianClosedBallOf q o (4 * r), |v t x| ≤ Q)
    (hvgrad : ∀ t ∈ Ioo (b - 4 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r),
      (g t).inner x (gradientFun (g t) (v t) x) (gradientFun (g t) (v t) x) ≤ G)
    (hlower : ∀ t ∈ Icc (b - 8 * r ^ 2) b, ∀ x ∈ riemannianClosedBallOf q o (4 * r),
      ∀ w : TangentSpace I x, q.inner x w w ≤ Λ * (g t).inner x w w)
    (hupper : ∀ t ∈ Icc (b - 8 * r ^ 2) b, ∀ x ∈ riemannianClosedBallOf q o (4 * r),
      ∀ w : TangentSpace I x, (g t).inner x w w ≤ Λ * q.inner x w w)
    (hvol : ∀ t ∈ Ioo (b - 8 * r ^ 2) b, ∀ x ∈ riemannianClosedBallOf q o (4 * r),
      |(1 / 2) * traceTimeDerivMetric I g t x| ≤ θ) :
    (g b).inner o (gradientFun (g b) (u b) o) (gradientFun (g b) (u b) o) ≤
      geometricMeanValueConstant (Module.finrank ℝ E) Λ (κ * r ^ 2) (θ * r ^ 2)
          ((2 * K + 2 * Q + (r ^ 2)⁻¹) * r ^ 2) /
        (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)) *
      (Real.exp (2 * (Q + θ) * (8 * r ^ 2)) *
          (Λ * r⁻¹ ^ 2 + timeCutoffDerivConstant / (4 * r ^ 2)) *
          ((8 * r ^ 2) * Real.sqrt (Λ ^ Module.finrank ℝ E) * (2 * (4 * A)) ^ 2 *
            (riemannianVolumeMeasure I M q).real (riemannianClosedBallOf q o (4 * r))) +
        r ^ 4 * G * A ^ 2 * ((4 * r ^ 2) * Real.sqrt (Λ ^ Module.finrank ℝ E) *
          (riemannianVolumeMeasure I M q).real (riemannianClosedBallOf q o (2 * r)))) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hac : b - 8 * r ^ 2 < b - 4 * r ^ 2 := by linarith
  have hcb : b - 4 * r ^ 2 ≤ b := by linarith
  have hsub : Icc (b - 4 * r ^ 2) b ⊆ Icc (b - 8 * r ^ 2) b := Icc_subset_Icc_left hac.le
  have hsubo : Ioo (b - 4 * r ^ 2) b ⊆ Ioo (b - 8 * r ^ 2) b := Ioo_subset_Ioo_left hac.le
  have h24 : riemannianBallOf q o (2 * r) ⊆ riemannianClosedBallOf q o (4 * r) :=
    fun _ hx => hx.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have h24c : riemannianClosedBallOf q o (2 * r) ⊆ riemannianClosedBallOf q o (4 * r) :=
    fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hK2 : IsCompact (riemannianClosedBallOf q o (2 * r)) :=
    hcpt.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o (2 * r)) h24c
  have hslice (t : ℝ) (ht : t ∈ Icc (b - 8 * r ^ 2) b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨ht, mem_univ y⟩)
  -- the ramped function `u' = rampAbove A (3A + u)`
  have hψ : ContDiff ℝ ∞ (rampAbove A) := contDiff_rampAbove A
  have hψd : Differentiable ℝ (rampAbove A) := hψ.differentiable (by simp)
  let u' : ℝ → M → ℝ := fun t x => rampAbove A (3 * A + u t x)
  have hu' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u') (Icc (b - 8 * r ^ 2) b ×ˢ univ) :=
    hψ.contMDiff.comp_contMDiffOn (contMDiffOn_const.add hu)
  have hlarge (t : ℝ) (ht : t ∈ Icc (b - 8 * r ^ 2) b) (x : M)
      (hx : x ∈ riemannianClosedBallOf q o (4 * r)) : A < 3 * A + u t x := by
    have := (abs_le.mp (hbound t ht x hx)).1
    linarith
  have hgrad' (t : ℝ) (ht : t ∈ Icc (b - 8 * r ^ 2) b) (x : M)
      (hx : x ∈ riemannianClosedBallOf q o (4 * r)) :
      gradientFun (g t) (u' t) x = gradientFun (g t) (u t) x := by
    have hd : MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) x :=
      (hslice t ht).mdifferentiableAt (by simp)
    have h1 := gradientFun_comp (g t) (f := fun y => 3 * A + u t y) (hψd (3 * A + u t x))
      (mdifferentiableAt_const.add hd)
    rw [deriv_rampAbove hA (hlarge t ht x hx), one_smul,
      gradientFun_add (g t) (f := fun _ => 3 * A) mdifferentiableAt_const hd,
      gradientFun_const, zero_add] at h1
    exact h1
  have hderiv' (t : ℝ) (ht : t ∈ Ioo (b - 8 * r ^ 2) b) (x : M) :
      HasDerivAt (fun s => u' s x) (deriv (rampAbove A) (3 * A + u t x) *
        (laplacian (metricCov (g t)) (g t) (u t) x - v t x * u t x)) t := by
    have h := (hψd (3 * A + u t x)).hasDerivAt.comp t ((heq t ht x).const_add (3 * A))
    exact h
  have hdu' : ContinuousOn (fun z : ℝ × M => deriv (fun s => u' s z.2) z.1)
      (Ioo (b - 8 * r ^ 2) b ×ˢ univ) := by
    intro z hz
    have hz' := (hu'.mono (prod_mono_left Ioo_subset_Icc_self)).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)
    exact (DifferentialGeometry.Geometry.contMDiffAt_deriv_fst hz').continuousAt.continuousWithinAt
  have hheat' (t : ℝ) (ht : t ∈ Ioo (b - 8 * r ^ 2) b) (x : M)
      (hx : x ∈ riemannianClosedBallOf q o (4 * r)) :
      deriv (fun s => u' s x) t ≤
        laplacian (LeviCivita (g t)) (g t) (u' t) x + Q * u' t x := by
    have ht' : t ∈ Icc (b - 8 * r ^ 2) b := Ioo_subset_Icc_self ht
    have hlt := hlarge t ht' x hx
    have hs := hslice t ht'
    have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => 3 * A + u t y) := contMDiff_const.add hs
    have hlap : laplacian (LeviCivita (g t)) (g t) (u' t) x =
        laplacian (LeviCivita (g t)) (g t) (u t) x := by
      have h1 := laplacian_comp (LeviCivita (g t)) (g t) (f := fun y => 3 * A + u t y)
        (x := x) hψd (differentiableAt_deriv_rampAbove hA hlt)
        (fun y => (hf y).mdifferentiableAt (by simp)) (gradientFun_mdiffAt (g t) hf x)
      rw [deriv_rampAbove hA hlt, deriv_deriv_rampAbove hA hlt, one_mul, zero_mul,
        add_zero] at h1
      refine h1.trans ?_
      exact laplacian_add_const (LeviCivita (g t)) (g t) (3 * A)
        (Filter.Eventually.of_forall fun y => (hs y).mdifferentiableAt (by simp))
        (gradientFun_mdiffAt (g t) hs x)
    rw [(hderiv' t ht x).deriv, deriv_rampAbove hA hlt, one_mul, hlap]
    have hu'x : u' t x = 3 * A + u t x := rampAbove_of_le hA hlt.le
    rw [hu'x]
    have hvb := hvabs t ht x hx
    have hub := hbound t ht' x hx
    have hprod : -(v t x * u t x) ≤ Q * A := by
      have h1 : |v t x * u t x| ≤ Q * A := by
        rw [abs_mul]; exact mul_le_mul hvb hub (abs_nonneg _) hQ
      linarith [neg_abs_le (v t x * u t x)]
    have hQA : Q * A ≤ Q * (3 * A + u t x) := mul_le_mul_of_nonneg_left (by linarith) hQ
    change laplacian (metricCov (g t)) (g t) (u t) x - v t x * u t x ≤
      laplacian (metricCov (g t)) (g t) (u t) x + Q * (3 * A + u t x)
    linarith
  -- the energy bound for `u'`, transferred to `u`
  have henergy :=
    RicciFlow.Analysis.Parabolic.CompactBall.bounded_subsolution_ball_gradient_energy_le q g hac
      hcb hg
    (zero_lt_one.trans_le hΛ) hΛ hθ hQ (by positivity : 0 < 4 * A) o
    (show 0 ≤ 2 * r by positivity) (show 2 * r < 3 * r by linarith)
    (show 3 * r < 4 * r by linarith) hcpt u' (fun t x => deriv (fun s => u' s x) t) hu'
    hdu' (fun t ht x => (hderiv' t ht x).differentiableAt.hasDerivAt)
    (fun t _ x => rampAbove_nonneg hA _)
    (fun t ht x hx => by
      change rampAbove A (3 * A + u t x) ≤ 4 * A
      rw [rampAbove_of_le hA (hlarge t ht x hx).le]
      linarith [(abs_le.mp (hbound t ht x hx)).2])
    hlower hupper hheat' (fun t ht x hx => (le_abs_self _).trans (hvol t ht x hx))
  have hEq : (∫ t in (b - 4 * r ^ 2)..b, ∫ x in riemannianClosedBallOf q o (2 * r),
      (g t).inner x (gradientFun (g t) (u' t) x) (gradientFun (g t) (u' t) x)
        ∂riemannianVolumeMeasure I M (g t)) =
      ∫ t in (b - 4 * r ^ 2)..b, ∫ x in riemannianClosedBallOf q o (2 * r),
        (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)
          ∂riemannianVolumeMeasure I M (g t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hcb] at ht
    apply setIntegral_congr_fun
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o
        (2 * r)).measurableSet
    intro x hx
    change (g t).inner x (gradientFun (g t) (u' t) x) (gradientFun (g t) (u' t) x) = _
    rw [hgrad' t (hsub ht) x (h24c hx)]
  rw [hEq] at henergy
  have hba : b - (b - 8 * r ^ 2) = 8 * r ^ 2 := by ring
  have hca : b - 4 * r ^ 2 - (b - 8 * r ^ 2) = 4 * r ^ 2 := by ring
  have hgap : 4 * r - 3 * r = r := by ring
  rw [hba, hca, hgap] at henergy
  -- the mean value for `w = r⁴ G A² + |∇u|²`
  set C : ℝ := 2 * K + 2 * Q + (r ^ 2)⁻¹ with hCdef
  have hC : (r ^ 2)⁻¹ ≤ C := by rw [hCdef]; linarith
  have hC0 : 0 ≤ C := (inv_nonneg.mpr hr2.le).trans hC
  set D : ℝ := r ^ 4 * G * A ^ 2 with hDdef
  have hD : 0 ≤ D := by positivity
  have hF := RicciFlow.Geometry.Operator.contMDiffOn_gradient_energy_of_joint_metric_within_normed
    g hg.contMDiffOn hu
  have hFs (t : ℝ) (ht : t ∈ Icc (b - 8 * r ^ 2) b) : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun y => (g t).inner y (gradientFun (g t) (u t) y) (gradientFun (g t) (u t) y)) :=
    hF.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨ht, mem_univ y⟩)
  have hmean := RicciFlow.Analysis.Parabolic.CompactBall.geometric_local_mean_value q hn g o
    (b := b) (Λ := Λ) (κ := κ) (θ := θ)
    (Q := C) (H₀ := r ^ 2) hr le_rfl hΛ hκ hθ hC0
    (hcpt.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o (4 * r))
      le_rfl) hRic (hg.mono hsub)
    (fun t x => D + (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x))
    (fun _ _ => -C)
    ((contMDiffOn_const.add hF).mono (prod_mono hsub (subset_univ _)))
    (fun t _ x _ => add_nonneg hD (metric_inner_self_nonneg (g t) x _))
    (fun t ht x hx w => hlower t (hsub ht) x (h24 hx) w)
    (fun t ht x hx w => hupper t (hsub ht) x (h24 hx) w)
    (fun _ _ _ _ => by rw [abs_neg, abs_of_nonneg hC0])
    (by
      intro t ht x hx
      have ht8 : t ∈ Ioo (b - 8 * r ^ 2) b := hsubo ht
      have hsF : ContMDiff I 𝓘(ℝ, ℝ) 2 (fun y => (g t).inner y (gradientFun (g t) (u t) y)
          (gradientFun (g t) (u t) y)) := (hFs t (Ioo_subset_Icc_self ht8)).of_le (by simp)
      rw [deriv_const_add, laplacian_add_const (LeviCivita (g t)) (g t) D
        (Filter.Eventually.of_forall (hsF.mdifferentiable (by norm_num)))
        ((gradientFun_contMDiffAt_one (g t) hsF.contMDiffAt).mdifferentiableAt one_ne_zero)]
      have hev := potential_gradient_norm_evolution_weighted_le isOpen_Ioo ht8 g u (v t)
        ((hu.mono (prod_mono_left Ioo_subset_Icc_self)).of_le (by simp))
        (hslice t (Ioo_subset_Icc_self ht8)) (hv t ht) x (S t x) (hmetric t ht x hx)
        (heq t ht8) (ε := r ^ 2) hr2 (hbound t (Ioo_subset_Icc_self ht8) x (h24 hx))
        (hcurv t ht x hx) (neg_le_of_abs_le (hvabs t ht8 x (h24 hx))) (hvgrad t ht x hx)
      change deriv (fun s => (g s).inner x (gradientFun (g s) (u s) x)
          (gradientFun (g s) (u s) x)) t -
        laplacian (metricCov (g t)) (g t)
          (fun y => (g t).inner y (gradientFun (g t) (u t) y)
            (gradientFun (g t) (u t) y)) x +
        -C * (D + (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)) ≤ 0
      have hCD : r ^ 2 * G * A ^ 2 ≤ C * D := by
        rw [hDdef]
        have h1 : r ^ 2 = (r ^ 2)⁻¹ * r ^ 4 := by field_simp
        have h2 : (r ^ 2)⁻¹ * r ^ 4 * (G * A ^ 2) ≤ C * r ^ 4 * (G * A ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity))
            (by positivity)
        calc r ^ 2 * G * A ^ 2 = (r ^ 2)⁻¹ * r ^ 4 * (G * A ^ 2) := by rw [← h1]; ring
          _ ≤ C * r ^ 4 * (G * A ^ 2) := h2
          _ = C * (r ^ 4 * G * A ^ 2) := by ring
      nlinarith [hev, hCD])
    (fun t ht x hx => hvol t (hsubo ht) x (h24 hx))
  -- conversion of the space-time integral
  have hinner : riemannianBallOf q o (2 * r) ⊆ riemannianClosedBallOf q o (2 * r) :=
    fun x hx => by
      change riemannianEDistOf q o x ≤ _
      exact le_of_lt hx
  have hmass := Integration.Measure.moving_cylinder_lintegral_add_const_le q g hcb
    (hg.mono hsub) (zero_lt_one.trans_le hΛ) hD hK2 hinner
    (fun t x => (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x))
    (hF.continuousOn.mono (prod_mono hsub (subset_univ _)))
    (fun t _ x _ => metric_inner_self_nonneg (g t) x _)
    (fun t ht x hx => hupper t (hsub ht) x (h24c hx)) henergy
  have hbc : b - (b - 4 * r ^ 2) = 4 * r ^ 2 := by ring
  rw [hbc] at hmass
  have hcoef : 0 ≤ geometricMeanValueConstant (Module.finrank ℝ E) Λ (κ * r ^ 2) (θ * r ^ 2)
      (C * r ^ 2) / (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)) :=
    div_nonneg (RicciFlow.Analysis.Parabolic.geometricMeanValueConstant_pos _
      (zero_lt_one.trans_le hΛ) _ _ _).le
      (mul_nonneg hr2.le measureReal_nonneg)
  have hh := hmean.trans (mul_le_mul_right hmass _)
  rw [← ENNReal.ofReal_mul hcoef] at hh
  have hnorm : 0 ≤ (g b).inner o (gradientFun (g b) (u b) o) (gradientFun (g b) (u b) o) :=
    metric_inner_self_nonneg (g b) o _
  have hrhs : 0 ≤ geometricMeanValueConstant (Module.finrank ℝ E) Λ (κ * r ^ 2) (θ * r ^ 2)
      (C * r ^ 2) / (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)) *
      (Real.exp (2 * (Q + θ) * (8 * r ^ 2)) *
          (Λ * r⁻¹ ^ 2 + timeCutoffDerivConstant / (4 * r ^ 2)) *
          ((8 * r ^ 2) * Real.sqrt (Λ ^ Module.finrank ℝ E) * (2 * (4 * A)) ^ 2 *
            (riemannianVolumeMeasure I M q).real (riemannianClosedBallOf q o (4 * r))) +
        D * ((4 * r ^ 2) * Real.sqrt (Λ ^ Module.finrank ℝ E) *
          (riemannianVolumeMeasure I M q).real (riemannianClosedBallOf q o (2 * r)))) := by
    apply mul_nonneg hcoef
    have htime := timeCutoffDerivConstant_nonneg
    have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
    have : 0 ≤ Q + θ := add_nonneg hQ hθ
    positivity
  have hn' := (ENNReal.ofReal_le_ofReal_iff hrhs).mp hh
  have hle : (g b).inner o (gradientFun (g b) (u b) o) (gradientFun (g b) (u b) o) ≤
      D + (g b).inner o (gradientFun (g b) (u b) o) (gradientFun (g b) (u b) o) := by
    linarith
  exact hle.trans hn'

end RicciFlow.Analysis.Parabolic.CompactBall
