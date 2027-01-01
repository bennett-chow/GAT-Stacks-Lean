/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
import RicciFlow.Bamler.MetricFlow.ComparisonReindex
import RicciFlow.Bamler.MetricFlow.ComparisonRetainGoodTimes
import RicciFlow.Order.OrdConnectedExhaustion
import Mathlib.Analysis.SpecificLimits.Basic
/-! # Journal Lemma 6.3 on compact time-intervals
One subsequence and one decreasing family of exceptional subsets of the limiting
interval, with null intersection, retaining J, give convergence on compact
time-intervals uniformly over every complement and time-wise outside the
intersection.
-/
open Set Function MeasureTheory Filter
open scoped ENNReal Topology
universe u v w
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B B' W J : Set ℝ}
  {C : Correspondence.{u, v} F A} {i j : ι}
  {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {r : ℝ}

/-- Pass from a comparison in one time restriction of a correspondence to the
restriction to a smaller measurable window of it. The exceptional set is exactly
the window part of the original one and all couplings are unchanged. -/
def AdmissibleComparison.restrictSubwindow {hB : B ⊆ A}
    (D : (C.restrictTime hB).AdmissibleComparison i j μ ν J r) (hW : MeasurableSet W)
    (hB'A : B' ⊆ A) (hB'B : B' ⊆ B) (hB'W : B' ⊆ W) (hBW : B ∩ W ⊆ B') :
    (C.restrictTime hB'A).AdmissibleComparison i j μ ν (J ∩ W) r where
  positive := D.positive
  exceptional := D.exceptional ∩ W
  measurable_exceptional := D.measurable_exceptional.inter hW.nullMeasurableSet
  exceptional_subset t ht := hBW ⟨D.exceptional_subset ht.1, ht.2⟩
  retained t ht := ⟨hBW ⟨(D.retained ht.1).1, ht.2⟩, fun h => (D.retained ht.1).2 h.1⟩
  defined t ht := by
    have hgood : (t : ℝ) ∈ B \ D.exceptional := ⟨hB'B ht.1, fun he => ht.2 ⟨he, hB'W ht.1⟩⟩
    exact ⟨⟨(D.defined hgood).1.1, ht.1⟩, ⟨(D.defined hgood).2.1, ht.1⟩⟩
  coupling t := D.coupling ⟨t, hB'B t.2.1, fun he => t.2.2 ⟨he, hB'W t.2.1⟩⟩
  isCoupling t := D.isCoupling ⟨t, hB'B t.2.1, fun he => t.2.2 ⟨he, hB'W t.2.1⟩⟩
  volume_le := (measure_mono inter_subset_left).trans D.volume_le
  kernel_cost_le s t hst := D.kernel_cost_le
    ⟨s, hB'B s.2.1, fun he => s.2.2 ⟨he, hB'W s.2.1⟩⟩
    ⟨t, hB'B t.2.1, fun he => t.2.2 ⟨he, hB'W t.2.1⟩⟩ hst
end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair
open MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ}

/-- Journal Lemma 6.3 on compact time-intervals, for an interval limit domain.
After passing to ONE subsequence there are decreasing exceptional subsets of the
limiting interval, all retaining the part of J in it, whose volumes tend to zero
and whose intersection is null, such that the subsequence converges on compact
time-intervals within the reindexed SAME correspondence: retaining J, uniformly
over every complement, and time-wise at every time outside the intersection. -/
theorem ConvergesWithinOnCompacts.exists_subsequence_timewise
    {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (hI : (I none).OrdConnected) (h : ConvergesWithinOnCompacts P C J) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ E : ℕ → Set ℝ, Antitone E ∧
      (∀ N, E N ⊆ I none ∧ J ∩ I none ⊆ I none \ E N) ∧
      Tendsto (fun N => volume (E N)) atTop (𝓝 0) ∧ volume (⋂ N, E N) = 0 ∧
      ConvergesWithinOnCompacts (fun o => P (o.map κ)) (C.reindex (Option.map κ)) J ∧
      (∀ N, ConvergesWithinOnCompacts (fun o => P (o.map κ)) (C.reindex (Option.map κ))
        (I none \ E N)) ∧
      ∀ t ∈ I none \ ⋂ N, E N,
        ConvergesWithinOnCompacts (fun o => P (o.map κ)) (C.reindex (Option.map κ))
          (J ∪ {t}) := by
  classical
  obtain ⟨a, b, -, -, hsub, hcof⟩ := hI.exists_Icc_exhaustion
  let K (m : ℕ) : Set ℝ := Icc (a m) (b m)
  let r (m : ℕ) : ℝ := (1 / 2) ^ m
  have hr (m : ℕ) : 0 < r m := pow_pos (by norm_num) m
  have hev (m : ℕ) : ∀ᶠ n in atTop,
      (C.restrictTime (inter_subset_left : A ∩ K m ⊆ A)).fDistanceWithin (some n) none
        (P (some n)).conjugate (P none).conjugate (J ∩ K m) < ENNReal.ofReal (r m) :=
    (h (a m) (b m) (hsub m)).2.2.eventually_lt_const (ENNReal.ofReal_pos.mpr (hr m))
  obtain ⟨κ, hκ, hκd⟩ := Filter.extraction_forall_of_eventually hev
  have hex (m : ℕ) : Nonempty
      ((C.restrictTime (inter_subset_left : A ∩ K m ⊆ A)).AdmissibleComparison (some (κ m))
        none (P (some (κ m))).conjugate (P none).conjugate (J ∩ K m) (r m)) := by
    obtain ⟨s, ⟨B⟩, hs⟩ := MetricFlow.Correspondence.fDistanceWithin_lt_iff.mp (hκd m)
    exact ⟨B.monoRadius ((ENNReal.ofReal_lt_ofReal_iff (hr m)).mp hs).le⟩
  let B (m : ℕ) := Classical.choice (hex m)
  -- the null part of the limiting interval outside the ambient time set
  have hZ : volume (I none \ A) = 0 := by
    apply measure_mono_null (t := ⋃ m, K m \ A) _ (measure_iUnion_null fun m =>
      (h (a m) (b m) (hsub m)).1)
    intro x hx
    obtain ⟨m, hm⟩ := (hcof x x (by simpa using hx.1)).exists
    exact mem_iUnion.mpr ⟨m, hm (left_mem_Icc.mpr le_rfl), hx.2⟩
  let D (N : ℕ) : Set ℝ := ⋃ k, (B (k + N)).exceptional
  let E (N : ℕ) : Set ℝ := I none ∩ (D N ∪ (I none \ A))
  have hDanti : Antitone D := by
    intro N M hNM t ht
    obtain ⟨k, hk⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨k + (M - N), by rwa [add_assoc, Nat.sub_add_cancel hNM]⟩
  have hEanti : Antitone E := fun N M hNM =>
    inter_subset_inter_right _ (union_subset_union_left _ (hDanti hNM))
  have hvolD (N : ℕ) : volume (D N) ≤ ∑' k, ENNReal.ofReal (r (k + N) ^ 2) :=
    (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => (B (k + N)).volume_le)
  have hsum : (∑' k, ENNReal.ofReal (r k ^ 2)) ≠ ∞ := by
    simp_rw [r, pow_right_comm (1 / 2 : ℝ) _ 2, ENNReal.ofReal_pow (sq_nonneg _)]
    exact (tsum_geometric_lt_top.mpr (by norm_num)).ne
  have hvolE : Tendsto (fun N => volume (E N)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_sum_nat_add (fun k => ENNReal.ofReal (r k ^ 2)) hsum) (fun _ => bot_le)
    intro N
    calc volume (E N) ≤ volume (D N ∪ (I none \ A)) := measure_mono inter_subset_right
      _ ≤ volume (D N) + volume (I none \ A) := measure_union_le _ _
      _ ≤ _ := by rw [hZ, add_zero]; exact hvolD N
  have hJA : J ∩ I none ⊆ A := by
    intro t ht
    obtain ⟨n, hn⟩ := ((h t t (by simpa using ht.2)).2.1).exists
    exact C.subset_ambient none (hn.2 ⟨ht.1, left_mem_Icc.mpr le_rfl⟩).2
  have hJE (N : ℕ) : J ∩ I none ⊆ I none \ E N := by
    intro t ht
    refine ⟨ht.2, fun hE => ?_⟩
    rcases hE.2 with hD | hA
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hD
      have hK := ((B (k + N)).exceptional_subset hk).2
      exact ((B (k + N)).retained ⟨ht.1, hK⟩).2 hk
    · exact hA.2 (hJA ht)
  -- convergence of the subsequence for any retained set eventually good in every window
  have hconv (L : Set ℝ) (hL : ∀ a' b', Icc a' b' ⊆ I none → ∀ᶠ m in atTop,
      L ∩ Icc a' b' ⊆ (A ∩ K m) \ (B m).exceptional) :
      ConvergesWithinOnCompacts (fun o => P (o.map κ)) (C.reindex (Option.map κ)) L := by
    refine (convergesWithinOnCompacts_iff _ _ L).mpr fun a' b' hab' =>
      ⟨(h a' b' hab').1, hκ.tendsto_atTop.eventually ((h a' b' hab').2.1.mono fun _ hn => hn.1),
        ?_⟩
    have hrzero : Tendsto (fun m => ENNReal.ofReal (r m)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1))
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    filter_upwards [hL a' b' hab', hcof a' b' hab', hrzero.eventually_lt_const hε]
      with m hgood hwin hbound
    have hB' := ((B m).retainGoodTimes hgood).restrictSubwindow measurableSet_Icc
      (inter_subset_left : A ∩ Icc a' b' ⊆ A)
      (fun t ht => ⟨ht.1, hwin ht.2⟩) inter_subset_right (fun t ht => ⟨ht.1.1, ht.2⟩)
    have hle := MetricFlow.Correspondence.fDistanceWithin_le_of_comparison
      (hB'.monoRetained (fun t ht => ⟨ht, ht.2⟩))
    exact (le_of_eq (fDistanceWithin_reindex (C := C.restrictTime
      (inter_subset_left : A ∩ Icc a' b' ⊆ A)) (Option.map κ) (a := some m) (b := none))).trans
      (hle.trans hbound.le)
  refine ⟨κ, hκ, E, hEanti, fun N => ⟨inter_subset_left, hJE N⟩, hvolE, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm _ bot_le
    exact ge_of_tendsto hvolE (Eventually.of_forall fun N => measure_mono (iInter_subset E N))
  · apply hconv
    intro a' b' hab'
    filter_upwards [hcof a' b' hab'] with m hwin t ht
    have ht' : t ∈ J ∩ I none := ⟨ht.1, hab' ht.2⟩
    exact ⟨⟨hJA ht', hwin ht.2⟩, ((B m).retained ⟨ht.1, hwin ht.2⟩).2⟩
  · intro N
    apply hconv
    intro a' b' hab'
    filter_upwards [hcof a' b' hab', eventually_ge_atTop N] with m hwin hm t ht
    refine ⟨⟨by_contra fun hA => ht.1.2 ⟨ht.1.1, Or.inr ⟨ht.1.1, hA⟩⟩, hwin ht.2⟩, ?_⟩
    intro hE
    exact ht.1.2 ⟨ht.1.1, Or.inl (mem_iUnion.mpr ⟨m - N, by rwa [Nat.sub_add_cancel hm]⟩)⟩
  · intro t ht
    obtain ⟨N, hN⟩ : ∃ N, t ∉ E N := by simpa only [mem_iInter, not_forall] using ht.2
    apply hconv
    intro a' b' hab'
    filter_upwards [hcof a' b' hab', eventually_ge_atTop N] with m hwin hm s hs
    rcases hs.1 with hJ | rfl
    · exact ⟨⟨hJA ⟨hJ, hab' hs.2⟩, hwin hs.2⟩, ((B m).retained ⟨hJ, hwin hs.2⟩).2⟩
    · refine ⟨⟨by_contra fun hA => hN ⟨ht.1, Or.inr ⟨ht.1, hA⟩⟩, hwin hs.2⟩, ?_⟩
      intro hE
      exact hN ⟨ht.1, Or.inl (mem_iUnion.mpr ⟨m - N, by rwa [Nat.sub_add_cancel hm]⟩)⟩
end Bamler.MetricFlowPair
