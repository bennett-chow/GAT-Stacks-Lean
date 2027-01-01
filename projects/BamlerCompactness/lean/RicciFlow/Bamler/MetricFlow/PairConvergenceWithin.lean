/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairDistanceWithin
/-! # Convergence of actual metric flow pairs within a correspondence -/
open Set Function TopologicalSpace MeasureTheory Filter
open scoped ENNReal Topology
namespace Bamler.MetricFlowPair
open Filter MeasureTheory
open scoped ENNReal Topology
universe u v
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ}

/-- Journal Definition6.1 on a whole ambient domain: the limiting ambient
time set is covered up to a null set, the actual source and limit embeddings
eventually retain J, and the within-distances tend to zero. Original pair
ambient intervals and actual source domains may differ. The compact-interval
variant is a separate contract. -/
def ConvergesWithin (P : ∀ o, MetricFlowPair.{u} (I o))
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ) : Prop :=
  volume (I none \ A) = 0 ∧
    (∀ᶠ n in atTop, J ⊆ C.commonTimes (some n) none) ∧
    Tendsto (fun n => C.fDistanceWithin (some n) none
      (P (some n)).conjugate (P none).conjugate J) atTop (𝓝 0)

/-- In Definition6.1, eventual common retained-time embeddings follow from
the within-distance limit itself: eventual finite distance yields an ACTUAL
comparison. Thus the exact definition is equivalent to conull ambient coverage
and the within-distance limit, without weakening its domain requirements. -/
theorem convergesWithin_iff (P : ∀ o, MetricFlowPair.{u} (I o))
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ) :
    ConvergesWithin P C J ↔ volume (I none \ A) = 0 ∧
      Tendsto (fun n => C.fDistanceWithin (some n) none
        (P (some n)).conjugate (P none).conjugate J) atTop (𝓝 0) := by
  refine ⟨fun h => ⟨h.1, h.2.2⟩, ?_⟩
  rintro ⟨hnull, hlim⟩
  refine ⟨hnull, ?_, hlim⟩
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0 : ℝ≥0∞) < 1)] with n hn
  obtain ⟨r, ⟨B⟩, _⟩ := MetricFlow.Correspondence.fDistanceWithin_lt_iff.mp hn
  exact B.subset_commonTimes

/-- When metric flow pairs converge within a correspondence, the ambient times at which the limit
flow has no actual time form a null set: they are exceptional for comparisons of arbitrarily
small radius. -/
theorem ConvergesWithin.volume_diff_times {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} (h : ConvergesWithin P C J) :
    volume (A \ (P none).times) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  have hε' : 0 < min 1 (ε : ℝ) := lt_min one_pos hε
  obtain ⟨n, hn⟩ := (h.2.2.eventually_lt_const (ENNReal.ofReal_pos.mpr hε')).exists
  obtain ⟨r, ⟨D⟩, hr⟩ := MetricFlow.Correspondence.fDistanceWithin_lt_iff.mp hn
  have hr' : r < min 1 (ε : ℝ) := (ENNReal.ofReal_lt_ofReal_iff hε').mp hr
  have h₁ := hr'.trans_le (min_le_left _ _)
  have h₂ := hr'.trans_le (min_le_right _ _)
  calc volume (A \ (P none).times) ≤ volume D.exceptional :=
        measure_mono fun s hs => Classical.by_contradiction fun he =>
          hs.2 (C.subset_domain none (D.defined ⟨hs.1, he⟩).2)
    _ ≤ ENNReal.ofReal (r ^ 2) := D.volume_le
    _ ≤ 0 + ε := by
        rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [D.positive])

/-- Convergence within a correspondence forces its ambient times outside the limit domain `I∞` to
be null. -/
theorem ConvergesWithin.volume_diff_eq_zero {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} (h : ConvergesWithin P C J) :
    volume (A \ I none) = 0 :=
  measure_mono_null (Set.sdiff_subset_sdiff_right (P none).subset) h.volume_diff_times

end Bamler.MetricFlowPair
