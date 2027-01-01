/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateVarianceBoundary
import RicciFlow.Bamler.MetricFlow.CorrespondenceProbabilityStability
import RicciFlow.Bamler.MetricFlow.PairTimewiseSubsequenceCompact

/-! # Distinguished probability variance at a retained time of a compact-window limit

Extracted from Bennett Chow's `PairVaryingConullLimit.lean` at commit
`f563ae1b1235ab3f40448fa2d1d703210f2f1b54` to isolate this window estimate.
The public declaration has a separate name so both modules may be imported together.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
universe u v
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}

/-- The restriction of a correspondence to a window inherits separable slices. -/
private theorem separable_restrictTime
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    [∀ t, SeparableSpace (C.Space t)] {B : Set ℝ} (hB : B ⊆ A) (t : B) :
    SeparableSpace ((C.restrictTime hB).Space t) :=
  inferInstanceAs (SeparableSpace (C.Space ⟨t, hB t.2⟩))

/-- The singleton window at a limit time: the restricted correspondence eventually embeds the
time for the sources and the limit, and its within-distance tends to zero. -/
private theorem ConvergesWithinOnCompacts.singleton_data
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (h : ConvergesWithinOnCompacts P C J) (t : (P none).times) (htJ : (t : ℝ) ∈ J) :
    ∃ N : ℕ, (∀ n, (t : ℝ) ∈
        (C.restrictTime (inter_subset_left : A ∩ Icc (t : ℝ) t ⊆ A)).times (some (n + N))) ∧
      (t : ℝ) ∈ (C.restrictTime (inter_subset_left : A ∩ Icc (t : ℝ) t ⊆ A)).times none ∧
      (∀ n, Icc (t : ℝ) t ⊆ I (some (n + N))) ∧
      Tendsto (fun n => (C.restrictTime (inter_subset_left : A ∩ Icc (t : ℝ) t ⊆ A)).fDistanceWithin
        (some (n + N)) none (P (some (n + N))).conjugate (P none).conjugate (J ∩ Icc (t : ℝ) t))
        atTop (𝓝 0) := by
  have hab : Icc (t : ℝ) t ⊆ I none := by
    rw [Icc_self]
    exact singleton_subset_iff.mpr ((P none).subset t.2)
  obtain ⟨-, hev, hlim⟩ := h t t hab
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have htI : (t : ℝ) ∈ J ∩ Icc (t : ℝ) t := ⟨htJ, le_rfl, le_rfl⟩
  have htN (n : ℕ) : (t : ℝ) ∈
      (C.restrictTime (inter_subset_left : A ∩ Icc (t : ℝ) t ⊆ A)).times (some (n + N)) :=
    ⟨((hN (n + N) (Nat.le_add_left N n)).2 htI).1,
      C.subset_ambient _ ((hN (n + N) (Nat.le_add_left N n)).2 htI).1, htI.2⟩
  exact ⟨N, htN, ⟨((hN N le_rfl).2 htI).2, (htN 0).2⟩,
    fun n => (hN (n + N) (Nat.le_add_left N n)).1, hlim.comp (tendsto_add_atTop_nat N)⟩

/-- Convergence on compact time-intervals passes eventual variance bounds of the sources to the
limit at every retained limit time.

Source: adapted from main's `ConvergesWithin.variance_le` (`PairProbabilityStability`). Exactly
what changed: convergence on compact time-intervals replaces whole-domain convergence; main's
`Correspondence.variance_le_of_tendsto_within` is applied to the restriction of the
correspondence to the singleton window `{t}`; the source bounds are required only eventually. -/
theorem ConvergesWithinOnCompacts.variance_le_of_retained_window
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    [∀ t, SeparableSpace (C.Space t)]
    (h : ConvergesWithinOnCompacts P C J) (t : (P none).times) (htJ : (t : ℝ) ∈ J)
    {V : ℝ≥0∞}
    (hv : ∀ᶠ n in atTop, ∀ ht : (t : ℝ) ∈ (P (some n)).times,
      (P (some n)).conjugate.variance ⟨t, ht⟩ ≤ V) :
    (P none).conjugate.variance t ≤ V := by
  obtain ⟨N, htN, htj, -, hlim⟩ := h.singleton_data t htJ
  let tA : (A ∩ Icc (t : ℝ) t : Set ℝ) := ⟨t, (htN 0).2⟩
  have := separable_restrictTime C (inter_subset_left : A ∩ Icc (t : ℝ) t ⊆ A) tA
  exact (C.restrictTime inter_subset_left).variance_le_of_tendsto_within
    (fun o => (P o).conjugate) (fun n => some (n + N)) none tA htN htj
    (show (t : ℝ) ∈ J ∩ Icc (t : ℝ) t from ⟨htJ, le_rfl, le_rfl⟩)
    hlim tendsto_const_nhds ((tendsto_add_atTop_nat N).eventually hv |>.mono fun n hn => hn _)

end Bamler.MetricFlowPair
