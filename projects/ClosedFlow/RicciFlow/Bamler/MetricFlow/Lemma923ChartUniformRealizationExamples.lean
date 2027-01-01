/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartUniformRealization
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationExamples
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceZeroDimExamples
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceExamples

/-!
# Non-vacuity of UC1 and UC6, the chart realization of uniform shape

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Definition 9.20 and Lemma 9.23. UC1 and UC6 of the L7-W plan (the project notes,
`Lemma923ChartUniformRealization`) are applied, with every hypothesis discharged and their
conclusions used:

- `pointPair_exists_window_between`: the explicit window (`Setting.exists_window_between`) for
  the constant one-point sequence over `ℝ` (`pointPair_setting`) at `T = 0`, `s₀ = -1`, `s' = 1`,
  `δ = 1/3`: it contains `[-1/12, 1/12]`.
- `pointPair_exists_chartRealization_uniformShape`: **dimension `0`**, the full headline
  `exists_chartRealization_of_chartFlows_uniformShape` on concrete data: the constant one-point
  sequence, its base point `x_i = x_∞` at time `0`, and the identity charts `onePointChart`, whose
  chart flows are the point `pointFlow` (`pointFlow_bounds`). The realization has the window
  `⊇ [-1/12, 1/12]`, and UC6 holds at every window time.
- `flatLine_uniformShape_limit`: **dimension `1`**, UC6 and the uniform room at the level of UC0's
  local flow limit of the constant sequence of the static flat line (`flatLine_bounds`): at every
  time of the window the closed limit ball of radius `uniformLimitBallRadius 1 1` is compact and
  lies in `M'`, eventually the pulled-back balls of radius `uniformStageBallRadius 1 1` lie in `M'`
  at every time of the window, and the chart balls of radius `3 · uniformRoomRadius 1 1` about the
  points of the closure of `M'` are captured at every time of `[-1, 1]`.

Labels: P. No C, no K.
-/

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.UniformRealizationExamples

open Lemma923Map Lemma923Map.Examples SmoothConvergence.Examples SmoothConvergence.ZeroDimExamples
open ChartFlow

/-- The margin of the window of the one-point examples: `min (1/2) (1/2) (1/12) = 1/12`. -/
theorem windowMargin_point : windowMargin (-1) 0 1 (1 / 3) = 1 / 12 := by
  norm_num [windowMargin]

/-- **The explicit window for the constant one-point sequence.** At `T = 0` with `s₀ = -1`,
`s' = 1`, `τ_i = 0` and `δ = 1/3`, the window of `Setting.exists_window_between` is
`(-1/12, 1/12)` exactly and has length `1/6 ≤ 1/3`. -/
theorem pointPair_exists_window_between :
    ∃ lo hi : ℝ, lo = -1 / 12 ∧ hi = 1 / 12 ∧ hi - lo ≤ 1 / 3 ∧ lo ≤ 0 - 1 / 12 ∧
      0 + 1 / 12 ≤ hi := by
  obtain ⟨lo, hi, -, hlen, -, -, -, hlo, hhi, hm₁, hm₂⟩ :=
    pointPair_setting.exists_window_between (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ))
      (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1) (τ := fun _ => 0)
      tendsto_const_nhds (δ := 1 / 3) (by norm_num)
  rw [windowMargin_point] at hm₁ hm₂
  refine ⟨lo, hi, by rw [hlo]; norm_num, by rw [hhi]; norm_num, hlen, hm₁, hm₂⟩

/-- **UC1 and UC6 in dimension `0`, on concrete data.** The constant one-point sequence over `ℝ`
with the identity charts `onePointChart` at the base point (whose chart flows are the point
`pointFlow`, with the bounds of Definition 9.20 at scale `1`) has a chart realization `D` of UC0's
local flow limit whose window contains `[-1/12, 1/12]` (the times `s₀ = -1`, `s' = 1`), whose
room is `uniformRoomRadius 0 1 > 0`, and which satisfies both UC6 clauses. -/
theorem pointPair_exists_chartRealization_uniformShape :
    ∃ (L : ChartFlowLimit (fun _ : ℕ => (onePointChart.toChartFlow (0 : EuclideanSpace ℝ (Fin 0))
          (basePoint.time : ℝ)).castDim (rfl : onePointChart.dim = 0))
        one_pos (terminalRadius 0 1 / 8) (4 * (Real.sqrt (distortion 0) * 1)))
      (D : Realization (fun _ : Option ℕ => pointPair) pointCorrespondence univ 0 L
        (fun _ => (basePoint.time : ℝ)) basePoint (fun _ => basePoint)),
      D.lo ≤ -1 / 12 ∧ 1 / 12 ≤ D.hi ∧ 0 < D.ρ₀ ∧
        (∀ w ∈ Ioo D.lo D.hi,
          IsCompact (riemannianClosedBallOf (D.limitMetric w) ⟨L.center, L.center_mem⟩
            (uniformLimitBallRadius 0 1)) ∧
          riemannianClosedBallOf (D.limitMetric w) ⟨L.center, L.center_mem⟩
            (uniformLimitBallRadius 0 1) ⊆ D.space) ∧
        ∀ᶠ k in atTop, ∀ w ∈ Ioo D.lo D.hi, ∀ q : L.domain,
          riemannianEDistOf (L.pullback k (w - (basePoint.time : ℝ))) ⟨L.center, L.center_mem⟩
              q < ENNReal.ofReal (uniformStageBallRadius 0 1) → q ∈ D.space := by
  obtain ⟨L, D, -, hlo, hhi, -, hρ₀, -, -, -, -, hU, hS⟩ :=
    exists_chartRealization_of_chartFlows_uniformShape pointPair_setting basePoint_converges
      (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ)) (show (-1 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 by norm_num) one_pos volume_zero_pos (φ₀ := id) strictMono_id
      (fun _ => onePointChart) (fun _ => rfl) (fun _ => (0 : EuclideanSpace ℝ (Fin 0)))
      (fun _ => mem_univ _) (fun _ => rfl) (fun _ => pointFlow_bounds)
      (fun _ _ _ => ⟨mem_univ _, univ_mem⟩)
  have h0 : (basePoint.time : ℝ) = 0 := rfl
  have hm : windowMargin (-1) (basePoint.time : ℝ) 1 (1 ^ 2 / 3) = 1 / 12 := by
    rw [h0]
    norm_num [windowMargin]
  rw [hm] at hlo hhi
  refine ⟨L, D, by linarith, by linarith, ?_, hU, hS⟩
  rw [hρ₀]
  exact uniformRoomRadius_pos one_pos

/-- **UC6 and the uniform room in dimension `1`.** For `α > 0` with the bounds of Definition 9.20
for the flat line at scale `1`, UC0's local flow limit `L` of the constant sequence of the flat line
satisfies, with `M'` the limit ball of radius `uniformSpaceRadius 1 1` at the base time:
- at every time `σ ∈ [-1/3, 1/3]`, the closed limit ball of radius `uniformLimitBallRadius 1 1`
  about the centre is compact, contains the centre, and lies in `M'`;
- for all large `k`, at every such `σ`, the pulled-back ball of radius `uniformStageBallRadius 1 1`
  about the centre lies in `M'`;
- for all large `k`, at every time `w ∈ [-1, 1]`, the chart balls of radius
  `3 · uniformRoomRadius 1 1` about the images of the points of the closure of `M'` are captured
  by the limit domain. -/
theorem flatLine_uniformShape_limit {α : ℝ} (hα : 0 < α) (hb : flatLine.Bounds 1 α) :
    ∃ L : ChartFlowLimit (fun _ : ℕ => flatLine) one_pos (terminalRadius 1 1 / 8)
        (4 * (Real.sqrt (distortion 1) * 1)),
      (∀ σ ∈ Icc (-(1 / 3) : ℝ) (1 / 3),
        IsCompact (riemannianClosedBallOf (L.limit σ) (⟨L.center, L.center_mem⟩ : L.domain)
          (uniformLimitBallRadius 1 1)) ∧
        (⟨L.center, L.center_mem⟩ : L.domain) ∈ riemannianClosedBallOf (L.limit σ)
          (⟨L.center, L.center_mem⟩ : L.domain) (uniformLimitBallRadius 1 1) ∧
        riemannianClosedBallOf (L.limit σ) (⟨L.center, L.center_mem⟩ : L.domain)
            (uniformLimitBallRadius 1 1) ⊆
          riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ (uniformSpaceRadius 1 1)) ∧
      (∀ᶠ k in atTop, ∀ σ ∈ Icc (-(1 / 3) : ℝ) (1 / 3),
        riemannianBallOf (L.pullback k σ) (⟨L.center, L.center_mem⟩ : L.domain)
            (uniformStageBallRadius 1 1) ⊆
          riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ (uniformSpaceRadius 1 1)) ∧
      ∃ N : ℕ, ∀ k ≥ N, ∀ w ∈ Icc (-1 : ℝ) 1,
        ∀ p ∈ closure (riemannianBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
          (uniformSpaceRadius 1 1)),
          riemannianBallOf (flatLine.metric w) (L.domainMap k p : EuclideanSpace ℝ (Fin 1))
              (3 * uniformRoomRadius 1 1) ⊆
            range (fun q => (L.domainMap k q : EuclideanSpace ℝ (Fin 1))) := by
  obtain ⟨L, -, hK, -, -⟩ := exists_chartFlowLimit_twoSided (fun _ => flatLine) one_pos hα
    fun _ => hb
  have hρM := uniformSpaceRadius_pos (n := 1) one_pos
  have hρM8 := uniformSpaceRadius_le 1 1
  have hwin : Icc (-(1 / 3) : ℝ) (1 / 3) = Icc ((-(1 ^ 2) + 1 ^ 2 / 3) / 2) (1 ^ 2 / 3) := by
    norm_num
  obtain ⟨-, -, N, hroom⟩ := ChartFlowLimit.exists_room_uniform (fun _ => hb) L hK
  refine ⟨L, fun σ hσ => ?_, ?_, N, fun k hk w hw p hp => ?_⟩
  · rw [hwin] at hσ
    obtain ⟨h1, h2⟩ := ChartFlowLimit.isCompact_closedBall_limit_subset (fun _ => hb) L hσ hρM
      (by linarith) hK
    refine ⟨h1, ?_, h2⟩
    change riemannianEDistOf _ _ _ ≤ _
    rw [riemannianEDistOf_self]
    exact zero_le
  · filter_upwards [ChartFlowLimit.eventually_ball_pullback_subset_ball_limit_zero (fun _ => hb) L
      hρM le_rfl (hK.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
        (riemannianClosedBallOf_mono _ _ (by linarith)))] with k hk σ hσ
    rw [hwin] at hσ
    exact hk σ hσ
  · have hwin' : Icc (flatLine.time - 1 ^ 2) (flatLine.time + 1 ^ 2) = Icc (-1) 1 := by norm_num
    rw [← hwin'] at hw
    exact (hroom k hk w hw p hp).trans inter_subset_left

end Bamler.MetricFlow.SmoothConvergence.UniformRealizationExamples
