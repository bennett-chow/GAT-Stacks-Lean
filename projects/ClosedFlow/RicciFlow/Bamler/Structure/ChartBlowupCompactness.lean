/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartKernelPointwiseGaussianCompactness
import RicciFlow.Analysis.Heat.ChartBlowupCompactLimit

/-! # Compactness of the rescaled densities over a chart-control child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5317–5325, step A1. We prove the frozen `ChartBlowupCompactnessStatement` (from
`ChartKernelPointwiseGaussianCompactness.lean`) over one named child,

* `ChartBlowupRescaledControlStatement`: the rescaled densities
  `u_n(T, y) = τ_n^{m/2} v(t - τ_n T, Φ_{τ_n}(y))` (`blowupRescaled`, forward time `T > 0`)
  are eventually smooth with eventually bounded mixed jets on each cylinder
  `[a, b] × B(0, R)`, `a > 0`, satisfy the Euclidean heat equation up to an error tending to
  zero pointwise, have eventual ball masses `≤ 1 + δ`, and concentrate at `0` at the parabolic
  scale.

The Euclidean analysis is proved, with no child, in
`RicciFlow.Analysis.Heat.ChartBlowup.exists_concentratingHeatLimit_of_rescaled`
(Arzelà–Ascoli extraction, limit equation, mass and concentration of the limit, and the slab
bound from the proved Euclidean local maximum principle). Nonnegativity of `u_n` is proved here
from `v ≥ 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn borelOf borelSpace_borelOf)
open RicciFlow.Analysis.Heat.BlowUp (densityMeasure)
open RicciFlow.Analysis.Heat.ChartBlowup (IsConcentratingHeatLimit)
open scoped Topology ENNReal NNReal Manifold ContDiff

universe u

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **The rescaled densities** `u_n(T, y) = τ_n^{m/2} v(t - τ_n T, Φ_{τ_n}(y))` in the blow-up
chart, in forward time `T`. -/
def blowupRescaled {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (v : ℝ → M → ℝ) (t : ℝ)
    (τs : ℕ → ℝ) (n : ℕ) (T : ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  τs n ^ ((m : ℝ) / 2) * v (t - τs n * T) (blowupChart p L (τs n) y)

/-- **Child (chart control of the rescaled densities).** Under the hypotheses of
`ChartBlowupCompactnessStatement`, for `τ_n > 0`, `τ_n → 0`, the rescaled densities
`u_n = blowupRescaled p L v t τs n` satisfy, on every cylinder `[a, b] × B(0, R)` with `a > 0`:
eventual smoothness and eventually bounded mixed jets `∂_y^j ∂_T^k` (time derivatives within
`[a, b]`); `∂_T u_n - Δ u_n → 0` pointwise; eventual ball masses `≤ 1 + δ`; and for each `ε` a
`D` with `∫_{B̄(0, D√T)} u_n(T) ≥ 1 - ε` eventually, for each `T > 0`.

*Why true.* `u_n` solves `∂_T u_n = Δ_{G_n} u_n + c_n u_n` with `G_n(T, y)` the coordinate
metric of `τ_n⁻¹ Φ_{τ_n}^* g(t - τ_n T)` and `c_n = τ_n R(t - τ_n T, Φ_{τ_n} y)`; since
`Φ_{τ_n}(y) = e⁻¹(e(p) + √τ_n L⁻¹ y)` and `‖L ·‖² = g_t(p)`, `G_n → δ` and `c_n → 0` locally
smoothly on `(0, ∞) × ℝ^m` (smoothness of `g` near `(p, t)`; `J ∈ 𝓝 t`, so
`t - τ_n T ∈ J` eventually on compact `T`-ranges, and `B(0, R)` lies in the rescaled chart
target eventually). The rescaled volume density `√det G_n → 1` uniformly on balls, so mass
`≤ 1` gives the ball masses, and with the proved repository interior estimate
`euclideanParabolicInterior` (local `L¹ ⇒` all jets, constants uniform in `n`) the jet bounds.
The jet bounds and `G_n → δ` in `C¹`, `c_n → 0`, give the approximate equation. The
concentration hypothesis at `s = t - τ_n T` (eventually within `τ₀` of `t`) with `ε/2` gives
`D`; the `g_s`-ball of radius `D √(τ_n T)` about `p` lies in `Φ_{τ_n}(B̄(0, 2D√T))` for large
`n` (`riemannianEDistOf_chart_escape`), and the density ratio tends to `1`, so `2D` works.
Non-vacuous and consistent: flat `ℝ^m`, `L = id`, `v` the backward Gaussian kernel, where
`u_n(T, ·)` is the Euclidean heat kernel at time `T` for every `n`. -/
def ChartBlowupRescaledControlStatement : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (g : ℝ → SmoothRiemannianMetric (𝓡 m) M) (J : Set ℝ),
    J.OrdConnected → RicciFlow.Geometry.IsRicciFlowOn g J → ∀ t : ℝ, J ∈ 𝓝 t →
    ∀ (p : M) (v : ℝ → M → ℝ),
    (∀ c ∈ J, ∀ d, c ≤ d → d < t → IsConjugateHeatOn g c d v) →
    (∀ s ∈ J, s < t → ∀ y, 0 ≤ v s y) →
    (∀ s ∈ J, s < t → densityMeasure g v s univ ≤ 1) →
    (∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ s ∈ J, t - τ₀ < s → s < t →
      1 - ENNReal.ofReal ε ≤
        densityMeasure g v s (riemannianBallOf (g s) p (D * Real.sqrt (t - s)))) →
    ∀ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
    (∀ w : EuclideanSpace ℝ (Fin m), ‖L w‖ ^ 2 = (g t).inner p w w) →
    ∀ τs : ℕ → ℝ, (∀ n, 0 < τs n) → Tendsto τs atTop (𝓝 0) →
      (∀ a b R : ℝ, 0 < a → a < b → ∀ᶠ n in atTop,
        ContDiffOn ℝ ∞ (Function.uncurry (blowupRescaled p L v t τs n)) (Icc a b ×ˢ ball 0 R)) ∧
      (∀ a b R : ℝ, 0 < a → a < b → ∀ k j : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ T ∈ Icc a b, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
          ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin k
            (fun s => blowupRescaled p L v t τs n s y) (Icc a b) T) x‖ ≤ C) ∧
      (∀ T : ℝ, 0 < T → ∀ x, Tendsto
        (fun n => deriv (fun s => blowupRescaled p L v t τs n s x) T -
          Laplacian.laplacian (blowupRescaled p L v t τs n T) x) atTop (𝓝 0)) ∧
      (∀ T : ℝ, 0 < T → ∀ R δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
        ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
          ENNReal.ofReal (blowupRescaled p L v t τs n T x) ≤ ENNReal.ofReal (1 + δ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop,
        1 - ENNReal.ofReal ε ≤ ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin m))
          (D * Real.sqrt T), ENNReal.ofReal (blowupRescaled p L v t τs n T x))

/-- **Compactness of the rescaled densities (A1) over the chart-control child.** -/
theorem chartBlowupCompactness_of_rescaledControl
    (hR : ChartBlowupRescaledControlStatement.{u}) :
    ChartBlowupCompactnessStatement.{u} := by
  intro m hm M _ _ _ _ _ g J hJ hRF t ht p v hv hv0 hmass hconc L hL τs hτs0 hτs
  obtain ⟨hsm, hjet, heq, hball, hconc'⟩ :=
    hR m hm g J hJ hRF t ht p v hv hv0 hmass hconc L hL τs hτs0 hτs
  have hnn : ∀ T : ℝ, 0 < T → ∀ x, ∀ᶠ n in atTop, 0 ≤ blowupRescaled p L v t τs n T x := by
    intro T hT x
    have hlim : Tendsto (fun n => t - τs n * T) atTop (𝓝 t) := by
      have := (tendsto_const_nhds (x := t)).sub (hτs.mul_const T)
      simpa using this
    filter_upwards [hlim.eventually ht] with n hn
    exact mul_nonneg (Real.rpow_nonneg (hτs0 n).le _)
      (hv0 _ hn (by nlinarith [hτs0 n]) _)
  obtain ⟨φ, hφ, w, hw, hconv⟩ :=
    RicciFlow.Analysis.Heat.ChartBlowup.exists_concentratingHeatLimit_of_rescaled
      (blowupRescaled p L v t τs) hsm hjet heq hnn hball hconc'
  refine ⟨φ, hφ, w, hw, fun R δ hδ => ?_⟩
  filter_upwards [hconv R δ hδ] with n hn y hy
  simpa [blowupRescaled] using hn y hy

end RicciFlow.Bamler.Structure
