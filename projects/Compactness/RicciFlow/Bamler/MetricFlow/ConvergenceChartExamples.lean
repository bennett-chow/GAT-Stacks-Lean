/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-!
# Checks of the atlas-member API (lane item A0a)

- `toSpaceTime_range_eq_empty_of_times_eq_empty`, `junkChart_range`: **the junk chart is junk**:
  a regular chart with empty times has empty image, so the junk stage charts of a finite
  modification carry no chart content.
- `comp_id_data`, `comp_comp_data`: `ConvergenceChart.comp` along the identity is the identity on
  the data, and successive restrictions are one restriction on the data (both `rfl`).
- `ofEventuallyEq_chart_of_le`, `ofEventuallyEq_times_of_lt`: the finite modification keeps the
  stage charts of the member from stage `N` on (up to the cast along `σ k = σ' k`) and uses the
  junk chart, with empty times, below `N`.

A genuine atlas member is not constructed here: its hereditary (c) needs the within-convergence
of points of the reindexed sequence to be characterized in the chart, and its (f) the `C^∞_loc`
convergence of chart densities; neither is available before lanes L7 and A0c, even for a constant
sequence of the one-point flow.
-/

open Set Filter

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence.ConvergenceChartExamples

/-- A regular chart with empty times has empty image. -/
theorem toSpaceTime_range_eq_empty_of_times_eq_empty {I' : Set ℝ} {F : MetricFlow.{u} I'}
    (φ : F.RegularChart) (h : φ.times = ∅) : range φ.toSpaceTime = ∅ := by
  refine range_eq_empty_iff.mpr ⟨fun p => ?_⟩
  exact eq_empty_iff_forall_notMem.mp h _ p.2.2

/-- **The junk chart is junk**: the chart of `exists_regularChart_empty_times` has a point but an
empty image. -/
theorem junkChart_range {I' : Set ℝ} (F : MetricFlow.{u} I') :
    ∃ φ : F.RegularChart, Nonempty φ.Carrier ∧ range φ.toSpaceTime = ∅ := by
  obtain ⟨φ, hφ, hne⟩ := exists_regularChart_empty_times F
  exact ⟨φ, hne, toSpaceTime_range_eq_empty_of_times_eq_empty φ hφ⟩

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- `ConvergenceChart.comp` along the identity is the identity on the data. -/
theorem comp_id_data (K : ConvergenceChart P C J) :
    (K.comp strictMono_id).lim = K.lim ∧ (∀ k, (K.comp strictMono_id).chart k = K.chart k) ∧
      ∀ k, (K.comp strictMono_id).toCarrier k = K.toCarrier k :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- Successive restrictions are one restriction, on the data. -/
theorem comp_comp_data (K : ConvergenceChart P C J) {κ κ' : ℕ → ℕ} (hκ : StrictMono κ)
    (hκ' : StrictMono κ') :
    ((K.comp hκ).comp hκ').lim = (K.comp (hκ.comp hκ')).lim ∧
      (∀ k, ((K.comp hκ).comp hκ').chart k = (K.comp (hκ.comp hκ')).chart k) ∧
      ∀ k, ((K.comp hκ).comp hκ').toCarrier k = (K.comp (hκ.comp hκ')).toCarrier k :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- From stage `N` on, the finite modification has the stage charts of the member. -/
theorem ofEventuallyEq_chart_of_le {σ σ' : ℕ → ℕ}
    (K : ConvergenceChart (fun o => P (o.map σ)) (C.reindex (Option.map σ)) J) {N : ℕ}
    (hN : ∀ k, N ≤ k → σ k = σ' k) {k : ℕ} (hk : N ≤ k) :
    HEq ((K.ofEventuallyEq hN).chart k) (K.chart k) :=
  (K.modStage_iff hN hk (fun _ d => HEq d.1 (K.chart k))).mpr HEq.rfl

/-- Below stage `N`, the finite modification uses the junk chart, with empty times. -/
theorem ofEventuallyEq_times_of_lt {σ σ' : ℕ → ℕ}
    (K : ConvergenceChart (fun o => P (o.map σ)) (C.reindex (Option.map σ)) J) {N : ℕ}
    (hN : ∀ k, N ≤ k → σ k = σ' k) {k : ℕ} (hk : k < N) :
    ((K.ofEventuallyEq hN).chart k).times = ∅ := by
  change (K.modStage hN k).1.times = ∅
  rw [ConvergenceChart.modStage, dite_eq_right (not_le.mpr hk)]
  exact (exists_regularChart_empty_times (P (some (σ' k))).flow).choose_spec.1

end Bamler.MetricFlow.SmoothConvergence.ConvergenceChartExamples
