/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTimewiseChartPairDistance
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealization

/-! # A common selection of original rows for comparison of two later poles

The selected physical rows precede the choice of earlier time, later time,
regular charts and compact sets of poles. The good times used to recover
the earlier distance can therefore be shared by all later tests.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow DifferentialGeometry
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- From any prescribed selection, choose a further subsequence giving
uniform two-chart distance convergence at times approaching each earlier slice. -/
theorem exists_original_rows_for_distances_at_later_times (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ (s T : ℝ), s < T → T < h → ∃ t : ℕ → ℝ,
      (∀ n, t n ∈ Ioo s T) ∧ Tendsto t atTop (𝓝 s) ∧
      ∀ n (K B : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅)
        (ht : t n ∈ K.lim.times) (ht' : t n ∈ B.lim.times)
        (S : Set K.lim.Carrier) (D : Set B.lim.Carrier), IsCompact S → IsCompact D →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
          ∃ (ha : t n ∈ (K.chart (κ i)).times) (hb : t n ∈ (B.chart (κ i)).times),
            ∀ x ∈ S, ∀ y ∈ D,
              |dist ((K.chart (κ i)).slice ⟨t n,ha⟩ (K.toCarrier (κ i) x))
                ((B.chart (κ i)).slice ⟨t n,hb⟩ (B.toCarrier (κ i) y)) -
                dist (K.lim.slice ⟨t n,ht⟩ x) (B.lim.slice ⟨t n,ht'⟩ y)| < ε := by
  let setting := (P.original_strict_past_setting full conc).comp_strictMono hσ
  obtain ⟨κ,hκ,Z,null,good⟩ := setting.exists_timewise strictMono_id
  refine ⟨κ,hκ,?_⟩
  intro s T hs before
  have existsTime (a b : ℝ) (hab : a < b) : ∃ z ∈ Ioo a b, z ∉ Z := by
    by_contra! fail
    have zero : volume (Ioo a b) = 0 := measure_mono_null fail null
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at zero
    linarith
  choose t ht hz using fun n : ℕ => existsTime s (min T (s + 1 / ((n : ℝ) + 1)))
    (lt_min hs (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := n))))
  have between (n : ℕ) : t n ∈ Ioo s T := ⟨(ht n).1, (lt_min_iff.mp (ht n).2).1⟩
  have near : Tendsto t atTop (𝓝 s) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n : ℕ => s + 1 / ((n : ℝ) + 1)) atTop (𝓝 s) by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add s)
      (fun n => (between n).1.le) (fun n => (lt_min_iff.mp (ht n).2).2.le)
  refine ⟨t,between,near,?_⟩
  intro n K B htK htB S D hS hD ε pos
  have inTime : t n ∈ P.originalOpenTimes none := (between n).2.trans before
  have future : ∀ T', IsGreatest (P.originalOpenTimes none) T' → t n < T' :=
    fun _ top => (between n).2.trans_le (top.2 before)
  exact closedSlice_timewise_distances_on_two_chart_compacts K B (K.timewise_tendsto setting)
    (B.timewise_tendsto setting) κ hκ (t n) htK htB
    (good (t n) ⟨inTime,hz n⟩ id strictMono_id).converges
    future S D hS hD ε pos

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
