/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.IntrinsicLimit

/-!
# Intrinsicness of an established limit with a terminal singleton

This is the unnumbered intrinsicness lemma after `eq_setup_Mi_to_XX` in Bamler,
*Structure theory of non-collapsed limits of Ricci flows* (arXiv 2009.03243v2).
The convergent metric-flow-pair setup is assumed. Theorem 8.3 of the completed
compactness theory supplies almost-always intrinsicness of the limit; corrected
Theorem 8.2 supplies intrinsicness before its greatest actual time. At that time,
the actual singleton slice is a length space.

The actual time domain is assumed to be an interval independently of the ambient
limit domain. Neither a bounded past nor a finite-volume hypothesis is needed.
-/

set_option autoImplicit false

open Set
open scoped NNReal

universe u v

namespace RicciFlow.Bamler.Structure

/-- A future-continuous limit of almost-always intrinsic metric-flow pairs is
intrinsic when its actual times form an interval with a greatest time whose
slice is a singleton. The later nonempty slice in corrected II Theorem 8.2 is
the actual terminal slice, carrying the pair's probability measure. -/
theorem limit_isIntrinsic_of_futureContinuous
    {I : Option ℕ → Set ℝ} {A J : Set ℝ}
    {P : ∀ o, Bamler.MetricFlowPair.{u} (I o)}
    {C : Bamler.MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (hconv : Bamler.MetricFlowPair.ConvergesWithinOnCompacts P C J)
    (hI : (I none).OrdConnected)
    (hTimes : (P none).times.OrdConnected)
    {H : ℝ≥0} (hH : ∀ o, (P o).flow.IsHConcentrated H)
    (hsource : ∀ n, (P (some n)).flow.IsAlmostAlwaysIntrinsic)
    (hfuture : (P none).flow.IsFutureContinuous)
    (T : (P none).times) (hT : ∀ t : (P none).times, t ≤ T)
    [Subsingleton ((P none).flow.Slice T)] :
    (P none).flow.IsIntrinsic := by
  have hterminal : (P none).flow.IsIntrinsicAt T := isLengthSpace_of_subsingleton
  have hae := hconv.isAlmostAlwaysIntrinsic hI hH hsource
  have hdense : Dense {t : (P none).times | (P none).flow.IsIntrinsicAt t} := by
    apply Metric.dense_iff.mpr
    intro t ε hε
    by_cases ht : t = T
    · subst t
      exact ⟨T, by simpa using hε, hterminal⟩
    have htt : t < T := lt_of_le_of_ne (hT t) ht
    have hab : (t : ℝ) < min (T : ℝ) ((t : ℝ) + ε) :=
      lt_min htt (lt_add_of_pos_right _ hε)
    obtain ⟨s, hs, hsbad⟩ := exists_mem_Ioo_notMem_of_volume_eq_zero hae hab
    have hsI : s ∈ (P none).times :=
      hTimes.out t.property T.property ⟨hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
    have hsgood : (P none).flow.IsIntrinsicAt ⟨s, hsI⟩ := by
      by_contra hbad
      exact hsbad ⟨⟨s, hsI⟩, hbad, rfl⟩
    refine ⟨⟨s, hsI⟩, ?_, hsgood⟩
    change dist s (t : ℝ) < ε
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
    have hslt : s < (t : ℝ) + ε := hs.2.trans_le (min_le_right _ _)
    exact sub_lt_iff_lt_add.mpr (by simpa [add_comm] using hslt)
  intro t
  by_cases ht : t = T
  · subst t
    exact hterminal
  have htt : t < T := lt_of_le_of_ne (hT t) ht
  have hsupp : (P none).flow.sliceSupport t = univ := by
    rw [← Bamler.MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport
      (P none).flow (P none).conjugate t T htt]
    exact (P none).fullSupport t
  exact (P none).flow.isIntrinsicAt_of_isFutureContinuousAt hTimes (hH none)
    hdense (fun _ hs => hs) hsupp (hfuture t) ⟨T, htt, (P none).nonempty_slice T⟩

end RicciFlow.Bamler.Structure
