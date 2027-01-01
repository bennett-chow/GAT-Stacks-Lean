/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitAdapter
import DifferentialGeometry.Geometry.Metric.LocalMetricBallContainment
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds

/-!
# Local flow limits: re-windowing and stage balls inside a compact limit ball

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Definition 9.20 and Lemma 9.23 (`Lem_smooth_conv_local`). This file is flow-generic
infrastructure for UC0 of the L7-W plan (the project notes §1.3,
the project notes): a local flow limit with a compact limit ball of a radius
that does not depend on the subsequence.

## The Cheeger–Gromov domain-size gap

A `LocalFlowLimit` (`LocalFlowLimitAdapter`) does not control the size of its domain in the limit
metric. A *stretched collar* satisfies every field with an arbitrarily small compact ball about
the centre:
- the domain is the Euclidean disc of radius `ε`, with static flat flows;
- the `k`-th chart is the identity on `|x| ≤ ε - 1/k` and stretches the collar `[ε - 1/k, ε)`
  onto `[ε - 1/k, 10)`.

The pulled-back metrics converge on every compact subset of the disc, but not uniformly up to its
boundary. UC0 closes the gap by consuming the lead's two-sided stage of IC-95,
`LocalFlowLimitAdapter.exists_twoSided_localFlowLimit` (`LocalFlowLimitTwoSidedAssembly`): its
limit balls at the base time have compact closure. This file supplies the two flow-generic steps
of that consumption. The chart-flow step is `Lemma923ChartUniformLimit`.

## Main definitions and results

- `LocalFlowLimit.rewindow`: **re-windowing.** A local flow limit on `[(s + t)/2, t]` is one on
  `[(s' + t)/2, t]` when the two midpoints are equal, with any terminal capture radius `r'` and
  ball radius `R'` that its charts satisfy. Every other field is copied, so every projection
  agrees by `rfl`. This absorbs the window `(2a - b, b)` of IC-95 into the window `(-r², r²/3)` of
  `ChartFlowLimit`; the reals are equal but not definitionally equal.
- `LocalFlowLimit.eventually_ball_pullback_subset`: **stage balls inside a compact limit ball.**
  At any window time `σ`, if the limit ball `B_{L.limit σ}(c, ρ)` has compact closure, then for
  all large `k` the pulled-back ball `B_{L.pullback k σ}(c, ρ/4)` lies in it, hence in one compact
  subset of the domain. This is the stage form that UC3 and UC6 of the L7-W plan need.

## Implementation notes

`eventually_ball_pullback_subset` uses `L.tendsto` at the fixed time `σ`, DifferentialGeometry's
`MetricCInfConvergenceOnCompacts.eventually_quadratic_bounds` (the reference metric
`L.metric.restrictOpen L.domain` is not the limit `L.limit σ`), and DifferentialGeometry's
first-exit lemma `Geometry.Metric.riemannianEDistOf_ball_subset_of_local_quad`.

## Labels

P: infrastructure, proved from the stated hypotheses. No C, no K.
-/

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

universe u

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i}

/-- **Re-windowing a local flow limit.** A local flow limit `L` of `g` around `y` on the window
`[(s + t)/2, t]`, with terminal capture radius `r` and ball radius `R`, is a local flow limit on
the window `[(s' + t)/2, t]` when the midpoints agree (`hmid`), with any terminal capture radius
`r'` (`hcap`) and ball radius `R'` (`himg`) that its charts satisfy. The subsequence, limit
manifold, domain, centre, charts, pulled-back families and limit flow are those of `L`. -/
def LocalFlowLimit.rewindow {s s' t r r' R R' : ℝ} {hst : s < t}
    (L : LocalFlowLimit g y hst r R) (hst' : s' < t) (hmid : (s' + t) / 2 = (s + t) / 2)
    (hcap : ∀ k, riemannianClosedBallOf (g (L.sub k) t) (y (L.sub k)) r' ⊆
      Subtype.val '' (L.chart k '' (L.domain : Set L.Q)))
    (himg : ∀ k, Subtype.val '' (L.chart k '' closure (L.domain : Set L.Q)) ⊆
      riemannianClosedBallOf (g (L.sub k) t) (y (L.sub k)) (R' / 4)) :
    LocalFlowLimit g y hst' r' R' where
  sub := L.sub
  strictMono_sub := L.strictMono_sub
  Q := L.Q
  metric := L.metric
  domain := L.domain
  center := L.center
  chart := L.chart
  isCompact_closure_domain := L.isCompact_closure_domain
  center_mem := L.center_mem
  closure_subset_source := L.closure_subset_source
  chart_center := L.chart_center
  closedBall_subset := hcap
  image_subset := himg
  pullback := L.pullback
  pullback_inner := L.pullback_inner
  limit := L.limit
  limit_terminal := L.limit_terminal
  isSolutionOn_limit := by
    have key : ∀ (a : ℝ) (ha : a ≤ t), a = (s + t) / 2 →
        IsSolutionOn (toSolutionOn L.limit (RealTimeInterval.closed a t ha)) := by
      rintro a ha rfl
      exact L.isSolutionOn_limit
    exact key _ _ hmid
  tendsto := by
    rw [hmid]
    exact L.tendsto

/-- **Stage balls inside a relatively compact limit ball.** Let `L` be a local flow limit, `σ` a
time of its window `[(s + t)/2, t]` and `ρ > 0`. If the ball `B_{L.limit σ}(c, ρ)` of the limit
flow at time `σ` about the centre `c` has compact closure in the domain, then for all large `k`
the ball `B_{L.pullback k σ}(c, ρ/4)` of the pulled-back metric lies in `B_{L.limit σ}(c, ρ)`.
Eventually the limit metric is at most `4` times the pulled-back metric on the compact closure
(`MetricCInfConvergenceOnCompacts.eventually_quadratic_bounds`), and a curve that leaves the
limit ball must cross it (`Geometry.Metric.riemannianEDistOf_ball_subset_of_local_quad`). -/
theorem LocalFlowLimit.eventually_ball_pullback_subset {s t r R : ℝ} {hst : s < t}
    (L : LocalFlowLimit g y hst r R) {σ : ℝ} (hσ : σ ∈ Icc ((s + t) / 2) t) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hK : IsCompact (closure (riemannianBallOf (L.limit σ)
      (⟨L.center, L.center_mem⟩ : L.domain) ρ))) :
    ∀ᶠ k in atTop, riemannianBallOf (L.pullback k σ) (⟨L.center, L.center_mem⟩ : L.domain)
      (ρ / 4) ⊆ riemannianBallOf (L.limit σ) ⟨L.center, L.center_mem⟩ ρ := by
  have hconv : MetricCInfConvergenceOnCompacts (fun k => L.pullback k σ) (L.limit σ)
      (L.metric.restrictOpen L.domain) := by
    intro K hK p ε hε
    obtain ⟨N, hN⟩ := L.tendsto K hK p ε hε
    exact ⟨N, fun k hk => hN k hk σ hσ⟩
  have : LocallyCompactSpace L.Q := ChartedSpace.locallyCompactSpace E L.Q
  have : LocallyCompactSpace L.domain := L.domain.isOpen.locallyCompactSpace
  filter_upwards [hconv.eventually_quadratic_bounds hK (ε := 3 / 4) (by norm_num)] with k hk
  have hsub := Geometry.Metric.riemannianEDistOf_ball_subset_of_local_quad (L.limit σ)
    (L.pullback k σ) ⟨L.center, L.center_mem⟩ ⟨L.center, L.center_mem⟩ (r := ρ) (Q := 4) hρ
    (by norm_num)
    (by rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.2 (by positivity))
    (fun q hq v => by
      have := (hk q (subset_closure hq) v).1
      linarith)
  have hs4 : ρ / (2 * Real.sqrt 4) = ρ / 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  rw [hs4] at hsub
  exact hsub

end RicciFlow.Geometry.LocalFlowLimitAdapter
