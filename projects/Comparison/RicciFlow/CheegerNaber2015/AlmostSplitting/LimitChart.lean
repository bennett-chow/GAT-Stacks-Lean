/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.MetricChartFiber

/-!
# Compactness of metric charts with vanishing distortion

The local chart, both metric bounds, and the covered ambient ball pass to
the limit simultaneously. Approximate charts may be discontinuous.
-/

noncomputable section

open Set Metric Filter
open scoped Topology NNReal

namespace Metric

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

private theorem exists_ultralimit_mem_of_eventually_mem_compact
    {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {ι : Type*} (U : Ultrafilter ι) (f : ι → X) (h : ∀ᶠ i in (U : Filter ι), f i ∈ S) :
    ∃ z ∈ S, Tendsto f U (𝓝 z) :=
  hS.ultrafilter_le_nhds' (U.map f) h

/-- Uniform approximately bi-Lipschitz charts in a proper target, with the
same covered ball up to vanishing error, converge along one ultrafilter to
an actual metric chart of exactly the same radii and distortion. -/
theorem admitsEuclideanMetricChart_of_approximate_charts {n : ℕ} {Y : Type*}
    [MetricSpace Y] [ProperSpace Y] (p : Y) {a A ρ : ℝ} {C : ℝ≥0}
    (haA : a < A) (hA : 0 < A) (F : ℕ → Euc n → Y) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hbase : Tendsto (fun i => F i 0) atTop (𝓝 p))
    (hu : ∀ᶠ i in atTop, ∀ v ∈ ball 0 A, ∀ w ∈ ball 0 A,
      dist (F i v) (F i w) ≤ C * dist v w + δ i)
    (hl : ∀ᶠ i in atTop, ∀ v ∈ closedBall 0 a, ∀ w ∈ closedBall 0 a,
      dist v w ≤ C * (dist (F i v) (F i w) + δ i))
    (hc : ∀ y ∈ ball p ρ, ∀ᶠ i in atTop, ∃ w ∈ closedBall 0 a, dist (F i w) y ≤ δ i) :
    AdmitsEuclideanMetricChart n p a A ρ C := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hlim (v : Euc n) : ∃ z : Y, v ∈ ball 0 A → Tendsto (fun i => F i v) U (𝓝 z) := by
    by_cases hv : v ∈ ball 0 A
    · have hbounded : ∀ᶠ i in (U : Filter ℕ), F i v ∈ closedBall p (C * dist v 0 + 2) := by
        apply hU
        filter_upwards [hu, hbase.eventually (ball_mem_nhds p zero_lt_one),
          hδ.eventually_lt_const zero_lt_one] with i hui hbi hdi
        change dist (F i 0) p < 1 at hbi
        exact (dist_triangle _ (F i 0) _).trans
          (by linarith [hui v hv 0 (mem_ball_self hA)])
      obtain ⟨z, _, hz⟩ := exists_ultralimit_mem_of_eventually_mem_compact
        (isCompact_closedBall p _) U (fun i => F i v) hbounded
      exact ⟨z, fun _ => hz⟩
    · exact ⟨p, fun h => (hv h).elim⟩
  choose φ hφ using hlim
  have hδU := hδ.mono_left hU
  have hin : closedBall (0 : Euc n) a ⊆ ball 0 A := closedBall_subset_ball haA
  refine ⟨φ, tendsto_nhds_unique (hφ 0 (mem_ball_self hA)) (hbase.mono_left hU),
    LipschitzOnWith.of_dist_le_mul ?_, ?_, ?_⟩
  · intro v hv w hw
    have he := le_of_tendsto_of_tendsto ((hφ v hv).dist (hφ w hw))
      (tendsto_const_nhds.add hδU) (hU (hu.mono fun _ hi => hi v hv w hw))
    simpa using he
  · intro v hv w hw
    have he := le_of_tendsto_of_tendsto tendsto_const_nhds
      ((((hφ v (hin hv)).dist (hφ w (hin hw))).add hδU).const_mul (C : ℝ))
      (hU (hl.mono fun _ hi => hi v hv w hw))
    simpa using he
  · intro y hy
    let w (i : ℕ) := Classical.epsilon (fun w : Euc n =>
      w ∈ closedBall 0 a ∧ dist (F i w) y ≤ δ i)
    have hw : ∀ᶠ i in (U : Filter ℕ), w i ∈ closedBall 0 a ∧ dist (F i (w i)) y ≤ δ i :=
      hU ((hc y hy).mono fun _ hi => Classical.epsilon_spec hi)
    obtain ⟨v, hv, hwv⟩ := exists_ultralimit_mem_of_eventually_mem_compact
      (isCompact_closedBall (0 : Euc n) a) U w (hw.mono fun _ hi => hi.1)
    refine ⟨v, hv, dist_le_zero.mp ?_⟩
    have hd : Tendsto (fun i => dist v (w i)) U (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := v)).dist hwv
    have he := le_of_tendsto_of_tendsto ((hφ v (hin hv)).dist (tendsto_const_nhds (x := y)))
      (((hd.const_mul (C : ℝ)).add hδU).add hδU) (by
        filter_upwards [hU hu, hw] with i hui hwi
        exact (dist_triangle _ (F i (w i)) _).trans
          (add_le_add (hui v (hin hv) (w i) (hin hwi.1)) hwi.2))
    simpa using he

end Metric
