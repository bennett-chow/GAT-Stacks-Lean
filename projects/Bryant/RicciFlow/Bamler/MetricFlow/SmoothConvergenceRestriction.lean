/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairConvergenceRestriction
import RicciFlow.Bamler.MetricFlow.SmoothConvergence
/-! # The smooth-convergence setting on the strict past
Restrict all actual pairs and their correspondence, deriving every standing
assumption. A maximum retained strictly below the cutoff is an original maximum;
its intrinsicness and time-wise convergence are inherited rather than discarded.
-/
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
universe u v w
noncomputable section
namespace Bamler.MetricFlow
/-- The non-intrinsic times of a restriction form a subset of the original
null exceptional set. -/
theorem IsAlmostAlwaysIntrinsic.restrict {I : Set ℝ} {F : MetricFlow.{u} I}
    (h : F.IsAlmostAlwaysIntrinsic) {K : Set ℝ} (hKI : K ⊆ I) :
    (F.restrict hKI).IsAlmostAlwaysIntrinsic := by
  apply measure_mono_null (t := Subtype.val '' {t : I | ¬ F.IsIntrinsicAt t}) _ h
  rintro t ⟨s, hs, rfl⟩
  exact ⟨⟨s, hKI s.2⟩, hs, rfl⟩

end Bamler.MetricFlow
namespace Bamler.MetricFlow.SmoothConvergence
/-- The actual strict-past restrictions inherit the smooth-convergence setting,
including the terminal condition whenever an original maximum is retained. -/
theorem Setting.restrictOpenPast {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    {H : ℝ≥0} (hS : Setting P C J H) (T : ℝ) :
    Setting (fun o => (P o).restrict (inter_subset_left : I o ∩ Iio T ⊆ I o))
      (MetricFlowPair.restrictIndexedCorrespondence P C (Iio T)) (J ∩ Iio T) H := by
  refine {
    ordConnected := fun o => (hS.ordConnected o).inter ordConnected_Iio
    fullyDefined := fun o t ht => ⟨ht, hS.fullyDefined o ht.1⟩
    almostAlwaysIntrinsic := fun n => (hS.almostAlwaysIntrinsic n).restrict inter_subset_right
    hConcentrated := fun o => MetricFlow.IsHConcentrated.restrict _
      (hS.hConcentrated o) inter_subset_right
    leftOpen := ?_
    ambient := by rw [hS.ambient]
    converges := hS.converges.restrict (Iio T)
    terminal := ?_ }
  · intro o t ht
    obtain ⟨s, hs, hst⟩ := hS.leftOpen o t ht.1
    exact ⟨s, ⟨hs, hst.trans ht.2⟩, hst⟩
  · intro tm htm
    have hold : IsGreatest (I none) tm := by
      refine ⟨htm.1.1, fun x hx => ?_⟩
      by_contra hn
      have htx : tm < x := lt_of_not_ge hn
      have hm : tm < min x T := lt_min htx htm.1.2
      obtain ⟨s, hts, hsm⟩ := exists_between hm
      have hsi : s ∈ I none := (hS.ordConnected none).out htm.1.1 hx
        ⟨hts.le, (hsm.trans_le (min_le_left _ _)).le⟩
      have hsT : s < T := hsm.trans_le (min_le_right _ _)
      exact (not_le_of_gt hts) (htm.2 ⟨hsi, hsT⟩)
    obtain ⟨hJ, hintr⟩ := hS.terminal tm hold
    exact ⟨⟨hJ, htm.1.2⟩, fun o ht => hintr o ht.2⟩

end Bamler.MetricFlow.SmoothConvergence
