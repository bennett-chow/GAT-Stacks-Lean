/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointedPastConvergenceLimit

/-! # Pairs of the past of GIVEN converging points converge

Bamler II, arXiv:2003.07708v2, `synthflow31-arxiv-2.tex`, l.4147–4156 (journal Section 6.8,
before Theorem 6.24, by journal Theorem 6.18 (ii)). This is
`ConvergesWithinOnCompacts.exists_tendsto_fDistance_pointedPast` for points `xs` that are GIVEN
and converge within the correspondence (journal Definition 6.10, `PointConvergesWithin`), with
terminal times that are eventually the limit time. The proof is the same: journal Theorem 6.18 (ii)
for the backward kernels of the points (`tendsto_fDistanceWithin_truncate_of_hull`, whose hull is
the actual open past of the limit time) and the comparison of the pairs of the past by their
kernel flows (`Correspondence.fDistance_pointedPastPairIn_restrict_le`).
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
universe u v
noncomputable section

open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.Correspondence

namespace RicciFlow.Bamler.Structure

variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- **Pairs of the past of given converging points converge** (Bamler II, l.4147–4156; journal
Theorem 6.18 (ii)). Let metric flow pairs over an interval limit domain converge within a
correspondence on compact time-intervals, the limit flow being H-concentrated, and let given
points `xs o` at times `T o` converge within the correspondence (journal Definition 6.10), the
times being eventually the limit time `T none`. For every window `[a, T none]` of actual limit
times with `a < T none`, the pairs of the past of the points `xs (some n)`, restricted to the
window, converge to the pair of the past of `xs none` in the intrinsic distance. -/
theorem box27RowClose_tendsto_fDistance_pointedPast (h : ConvergesWithinOnCompacts P C J)
    (hI : (I none).OrdConnected) {H : ℝ≥0} (hH : (P none).flow.IsHConcentrated H)
    (T : ∀ o, (P o).times) (xs : ∀ o, (P o).flow.Slice (T o))
    (hpt : C.PointConvergesWithin T xs ∅)
    (htime : ∀ᶠ n in atTop, ((T (some n) : ℝ)) = T none)
    (a : ℝ) (hat : a < T none) (ha : Icc a (T none) ⊆ (P none).times) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ hn : Icc a (T none) ⊆ I (some n) ∩ Iic (T (some n) : ℝ),
      fDistance (((P (some n)).pointedPast (T (some n)) (xs (some n))).restrict hn)
        (((P none).pointedPast (T none) (xs none)).restrict
          fun _ hs => ⟨(P none).subset (ha hs), hs.2⟩) ∅ < ε := by
  set t : ℝ := (T none : ℝ) with ht_def
  let S : Option ℕ → Set ℝ := fun o => (P o).times ∩ Iio (T o : ℝ)
  have hS : ∀ o, S o ⊆ (P o).times := fun _ => inter_subset_left
  let μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow := fun o =>
    (P o).flow.kernelFlowFrom (T o) (xs o) inter_subset_left fun _ hs => hs.2.le
  have hμ : ConjugateFlowConvergesWithinOnCompactsIn C S hS μ ∅ (S none) :=
    ConjugateFlowConvergesWithinOnCompactsIn.congr_flows (K := S none) hpt.2
      fun o => conjugateFlowFrom_dirac _ _ _ _ _
  have hab : Icc a t ⊆ I none := ha.trans (P none).subset
  have hIoo : Ioo a t ⊆ I none := Ioo_subset_Icc_self.trans hab
  have hK : Ioo a t ⊆ S none := fun s hs => ⟨ha (Ioo_subset_Icc_self hs), hs.2⟩
  have hA : volume (Icc a t \ A) = 0 := (h a t hab).1
  have hlim := (h.mono (empty_subset J)).tendsto_fDistanceWithin_truncate_of_hull hI hS
    (fun _ _ hs _ ht' hst => ⟨hs, hst.trans_lt ht'.2⟩) hμ hat hIoo hK
    subset_rfl (fun _ hs => mem_Iic.mpr (le_of_lt hs.2))
    (fun _ hs => absurd hs.1 (notMem_empty _))
    (fun s hs _ => by
      obtain ⟨z, hz⟩ := (P none).flow.exists_isHCenter hH ⟨s, hs.1⟩ (T none)
        hs.2.le (xs none)
      refine ⟨z, ?_⟩
      rw [wassersteinOnePrimal_comm]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((P none).flow.wassersteinOnePrimal_le_of_isHCenter _ _ _ hz))
    hab
  filter_upwards [(h a t hab).2.1, hlim.eventually_lt_const hε, htime] with n hn hd htn
  refine ⟨fun _ hs => ⟨hn.1 hs, htn.symm ▸ hs.2⟩, ?_⟩
  have hnull : volume (Icc a t \ ((A ∩ S none) ∩ Icc a t)) = 0 := by
    refine measure_mono_null (fun s hs => ?_) (measure_union_null hA (measure_singleton t))
    by_cases hsA : s ∈ A
    · refine Or.inr (le_antisymm hs.1.2 (not_lt.mp fun hst => hs.2 ?_))
      exact ⟨⟨hsA, ha hs.1, hst⟩, hs.1⟩
    · exact Or.inl ⟨hs.1, hsA⟩
  refine lt_of_le_of_lt ?_ hd
  refine (fDistance_mono_retained _ _
    (empty_subset (((∅ ∩ S none) ∩ Icc a t) ∩ Icc a t))).trans ?_
  exact Correspondence.fDistance_pointedPastPairIn_restrict_le
    (t₀ := T) xs (fun o => (P o).subset) (fun o => (P o).null_compl)
    ((C.truncate S hS (inter_subset_left : A ∩ S none ⊆ A)).restrictTime
      (inter_subset_left : (A ∩ S none) ∩ Icc a t ⊆ A ∩ S none)) (some n) none _ _
    measurableSet_Icc.nullMeasurableSet hnull _

end RicciFlow.Bamler.Structure
