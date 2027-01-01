/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.MetricChartFiber
import Mathlib.Geometry.Manifold.ChartedSpace

/-! # A uniform bi-Lipschitz Euclidean atlas from metric chart data -/

noncomputable section

open Set Metric
open scoped NNReal

namespace Metric

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- A metric chart gives an actual open partial homeomorphism on the ball
of radius min(ρ,a/(C+1)). Both the chart and its inverse are C-Lipschitz. -/
theorem AdmitsEuclideanMetricChart.exists_openPartialHomeomorph {n : ℕ}
    {X : Type*} [MetricSpace X] {x : X} {a A ρ : ℝ} {C : ℝ≥0}
    (h : AdmitsEuclideanMetricChart n x a A ρ C) (ha : 0 < a) (haA : a < A) (hρ : 0 < ρ) :
    let r := min ρ (a / (C + 1))
    ∃ e : OpenPartialHomeomorph X (Euc n), e.source = ball x r ∧ e x = 0 ∧
      LipschitzOnWith C e e.source ∧ LipschitzOnWith C e.symm e.target := by
  classical
  obtain ⟨φ, hφ0, hu, hl, hc⟩ := h
  let r := min ρ (a / (C + 1))
  let T := ball (0 : Euc n) a ∩ φ ⁻¹' ball x r
  have hC : 0 < (C : ℝ) + 1 := by positivity
  have hr : 0 < r := lt_min hρ (div_pos ha hC)
  have hCa : C * r < a := by
    have hh := (le_div_iff₀ hC).mp (min_le_right ρ (a / (C + 1)))
    change r * ((C : ℝ) + 1) ≤ a at hh
    nlinarith
  let ψ (z : X) := Classical.epsilon (fun w : Euc n => w ∈ closedBall 0 a ∧ φ w = z)
  have hψ (z : X) (hz : z ∈ ball x r) : ψ z ∈ closedBall 0 a ∧ φ (ψ z) = z :=
    Classical.epsilon_spec (hc (ball_subset_ball (min_le_left ..) hz))
  have hψT (z : X) (hz : z ∈ ball x r) : ψ z ∈ T := by
    have hL := hl (ψ z) (hψ z hz).1 0 (mem_closedBall_self ha.le)
    rw [(hψ z hz).2, hφ0] at hL
    exact ⟨hL.trans_lt ((mul_le_mul_of_nonneg_left (mem_ball.mp hz).le C.coe_nonneg).trans_lt hCa),
      by change φ (ψ z) ∈ ball x r; rwa [(hψ z hz).2]⟩
  have hleft (w : Euc n) (hw : w ∈ T) : ψ (φ w) = w := by
    apply dist_le_zero.mp
    have hL := hl (ψ (φ w)) (hψ _ hw.2).1 w (ball_subset_closedBall hw.1)
    simpa only [(hψ _ hw.2).2, dist_self, mul_zero] using hL
  have hop : IsOpen T := (hu.continuousOn.mono (ball_subset_ball haA.le)).isOpen_inter_preimage
    isOpen_ball isOpen_ball
  have huT := hu.mono (fun z hz => (ball_subset_ball haA.le) (show z ∈ ball 0 a from hz.1) :
    T ⊆ ball (0 : Euc n) A)
  have hψL : LipschitzOnWith C ψ (ball x r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    simpa only [(hψ y hy).2, (hψ z hz).2] using hl (ψ y) (hψ y hy).1 (ψ z) (hψ z hz).1
  let e : OpenPartialHomeomorph X (Euc n) := {
    toFun := ψ
    invFun := φ
    source := ball x r
    target := T
    map_source' := fun _ hz => hψT _ hz
    map_target' := fun _ hw => hw.2
    left_inv' := fun _ hz => (hψ _ hz).2
    right_inv' := fun _ hw => hleft _ hw
    continuousOn_toFun := hψL.continuousOn
    continuousOn_invFun := huT.continuousOn
    open_source := isOpen_ball
    open_target := hop }
  refine ⟨e, rfl, ?_, hψL, huT⟩
  have h0 : (0 : Euc n) ∈ T := ⟨mem_ball_self ha, hφ0 ▸ mem_ball_self hr⟩
  exact hφ0 ▸ hleft 0 h0

/-- Uniform pointwise metric charts supply a genuine Euclidean charted-space
structure with uniformly bi-Lipschitz atlas and fixed ambient chart domains. -/
theorem exists_chartedSpace_of_euclideanMetricCharts {n : ℕ} {X : Type*} [MetricSpace X]
    {a A ρ : ℝ} {C : ℝ≥0} (ha : 0 < a) (haA : a < A) (hρ : 0 < ρ)
    (hc : ∀ x : X, AdmitsEuclideanMetricChart n x a A ρ C) :
    ∃ atlas : ChartedSpace (Euc n) X, ∀ x, (atlas.chartAt x).source = ball x (min ρ (a / (C + 1))) ∧
      atlas.chartAt x x = 0 ∧ LipschitzOnWith C (atlas.chartAt x) (atlas.chartAt x).source ∧
      LipschitzOnWith C (atlas.chartAt x).symm (atlas.chartAt x).target := by
  choose e he hb hu hl using fun x => (hc x).exists_openPartialHomeomorph ha haA hρ
  let atlas : ChartedSpace (Euc n) X := {
    atlas := range e
    chartAt := e
    mem_chart_source := fun x => by
      rw [he]; exact mem_ball_self (lt_min hρ (div_pos ha (by positivity)))
    chart_mem_atlas := fun x => mem_range_self x }
  exact ⟨atlas, fun x => ⟨he x, hb x, hu x, hl x⟩⟩

end Metric
