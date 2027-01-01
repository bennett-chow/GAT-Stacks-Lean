/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairConvergenceWithin
import RicciFlow.Bamler.MetricFlow.CorrespondenceWindow
/-! # Convergence within a correspondence on compact time-intervals
Journal Definition 6.1, compact-interval alternative. For every compact interval
of the limiting ambient domain, the original flows converge in the same actual
correspondence restricted to that interval, uniformly over the interval part of J.
-/
open Set Function MeasureTheory Filter
open scoped ENNReal Topology
namespace Bamler.MetricFlowPair
universe u v
variable {I : Option ℕ → Set ℝ} {A J K : Set ℝ}

/-- Journal Definition 6.1 on compact time-intervals: for every compact interval
`Icc a b` contained in the limiting ambient domain, the interval is covered by
the correspondence up to a null set; eventually it lies in the source ambient
domain (so the actual restricted pairs over it exist) and its part of J is
embedded for the source and limit flows; and the within-distance of the actual
pairs in the correspondence restricted to that interval, retaining the interval
part of J, tends to zero. Original pair domains may differ. -/
def ConvergesWithinOnCompacts (P : ∀ o, MetricFlowPair.{u} (I o))
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ) : Prop :=
  ∀ a b : ℝ, Icc a b ⊆ I none →
    volume (Icc a b \ A) = 0 ∧
      (∀ᶠ n in atTop, Icc a b ⊆ I (some n) ∧ J ∩ Icc a b ⊆ C.commonTimes (some n) none) ∧
      Tendsto (fun n => (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).fDistanceWithin
        (some n) none (P (some n)).conjugate (P none).conjugate (J ∩ Icc a b)) atTop (𝓝 0)

/-- As in the whole-domain case, eventual embedding of the interval part of J
follows from the within-distance limit on that interval. -/
theorem convergesWithinOnCompacts_iff (P : ∀ o, MetricFlowPair.{u} (I o))
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ) :
    ConvergesWithinOnCompacts P C J ↔ ∀ a b : ℝ, Icc a b ⊆ I none →
      volume (Icc a b \ A) = 0 ∧ (∀ᶠ n in atTop, Icc a b ⊆ I (some n)) ∧
        Tendsto (fun n => (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).fDistanceWithin
          (some n) none (P (some n)).conjugate (P none).conjugate (J ∩ Icc a b))
          atTop (𝓝 0) := by
  refine ⟨fun h a b hab => ⟨(h a b hab).1, (h a b hab).2.1.mono fun _ hn => hn.1,
    (h a b hab).2.2⟩, fun h a b hab => ?_⟩
  obtain ⟨hnull, hincl, hlim⟩ := h a b hab
  refine ⟨hnull, ?_, hlim⟩
  filter_upwards [hincl, hlim.eventually_lt_const (by norm_num : (0 : ℝ≥0∞) < 1)]
    with n hin hn
  obtain ⟨r, ⟨B⟩, _⟩ := MetricFlow.Correspondence.fDistanceWithin_lt_iff.mp hn
  refine ⟨hin, fun t ht => ?_⟩
  exact ⟨(B.subset_commonTimes ht).1.1, (B.subset_commonTimes ht).2.1⟩

/-- Convergence within a correspondence on the whole limiting domain implies
convergence on compact time-intervals in the same correspondence, whenever every
compact subinterval of the limit domain eventually lies in the source domains. -/
theorem ConvergesWithin.convergesWithinOnCompacts {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (h : ConvergesWithin P C J)
    (hincl : ∀ a b : ℝ, Icc a b ⊆ I none → ∀ᶠ n in atTop, Icc a b ⊆ I (some n)) :
    ConvergesWithinOnCompacts P C J := by
  refine (convergesWithinOnCompacts_iff P C J).mpr fun a b hab => ⟨?_, hincl a b hab, ?_⟩
  · exact measure_mono_null (sdiff_subset_sdiff_left hab) h.1
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2.2 (fun _ => bot_le)
      (fun _ => MetricFlow.Correspondence.fDistanceWithin_restrictWindow_le measurableSet_Icc)

/-- Convergence on compact time-intervals is monotone in the retained set. -/
theorem ConvergesWithinOnCompacts.mono {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (h : ConvergesWithinOnCompacts P C J) (hKJ : K ⊆ J) : ConvergesWithinOnCompacts P C K := by
  refine (convergesWithinOnCompacts_iff P C K).mpr fun a b hab =>
    ⟨(h a b hab).1, (h a b hab).2.1.mono fun _ hn => hn.1, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h a b hab).2.2
    (fun _ => bot_le) (fun _ => MetricFlow.Correspondence.fDistanceWithin_mono_retained
      (inter_subset_inter_left _ hKJ))
end Bamler.MetricFlowPair
