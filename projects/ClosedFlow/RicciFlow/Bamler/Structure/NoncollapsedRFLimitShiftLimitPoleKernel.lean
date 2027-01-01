/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointedPastConvergenceLimit

/-! # The backward kernels of given converging poles converge on the past

Bamler II, arXiv:2003.07708v2, `synthflow31-arxiv-2.tex`, the change of basepoint theorem
(journal Theorem 6.18 (ii)), used at l.4147–4156 (journal Section 6.8, before Theorem 6.24) and
in Bamler III, arXiv:2009.03243v2, `subsec_setup_limit` (l.4471–4480).

`tendsto_fDistanceWithin_truncate_poleKernel`: let metric flow pairs converge within a
correspondence on compact time-intervals, the limit flow being `H`-concentrated, and let GIVEN
poles `xs o` at times `T o` converge within the correspondence (journal Definition 6.10,
`PointConvergesWithin`). If the limit actual times contain an interval `(T₁, T none)` below
the limit time, then on every compact interval of the limit ambient domain the truncated flows
`𝒳ᵒ_{< T o}` with the backward kernels `ν_{xs o}` converge within the correspondence truncated at
the past of the limit time.

The terminal-time hypothesis of `tendsto_fDistanceWithin_truncate_of_hull` is met at the limit
time `T none` itself: the truncation of the limit is its open past `(P none).times ∩ (-∞, T none)`,
its hull is the open interval `(T₁, T none)`, and the first moments come from `H`-centers.

This step is shared by `NoncollapsedRFLimitShiftLimit.lean` (the shifted limit) and by the
truncation child `NoncollapsedRFLimitPoleTruncationStatement`
(`NoncollapsedRFLimitPoleDataProof.lean`), which needs the same convergence of the pole kernels.
It is the convergence step of `box27RowClose_tendsto_fDistance_pointedPast`
(`Box27RowCloseConverge.lean`), stated for the truncated correspondence itself.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
universe u v
noncomputable section

open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.Correspondence

namespace RicciFlow.Bamler.Structure

variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- **The kernels of given converging poles converge on the past** (Bamler II, journal
Theorem 6.18 (ii), the change of basepoint). Let metric flow pairs over an interval limit domain
converge within `C` on compact time-intervals, the limit flow being `H`-concentrated, and let
poles `xs o` at times `T o` converge within `C` (journal Definition 6.10). If the limit actual
times contain `(T₁, T none)` with `T₁ < T none`, then on every compact `[a, b]` of the limit
ambient domain the backward kernels `ν_{xs o}` on the open pasts `(P o).times ∩ (-∞, T o)`
converge within `C` truncated at these pasts and restricted to `[a, b]`. -/
theorem tendsto_fDistanceWithin_truncate_poleKernel (h : ConvergesWithinOnCompacts P C J)
    (hI : (I none).OrdConnected) {H : ℝ≥0} (hH : (P none).flow.IsHConcentrated H)
    (T : ∀ o, (P o).times) (xs : ∀ o, (P o).flow.Slice (T o))
    (hpt : C.PointConvergesWithin T xs ∅)
    {T₁ : ℝ} (hT₁ : T₁ < T none) (hIoo : Ioo T₁ (T none) ⊆ (P none).times)
    {a b : ℝ} (hab : Icc a b ⊆ I none) :
    Tendsto (fun n => ((C.truncate (fun o => (P o).times ∩ Iio (T o : ℝ))
        (fun _ => inter_subset_left)
        (inter_subset_left : A ∩ ((P none).times ∩ Iio (T none : ℝ)) ⊆ A)).restrictTime
        (inter_subset_left : (A ∩ ((P none).times ∩ Iio (T none : ℝ))) ∩ Icc a b ⊆
          A ∩ ((P none).times ∩ Iio (T none : ℝ)))).fDistanceWithin (some n) none
        ((P (some n)).flow.kernelFlowFrom (T (some n)) (xs (some n)) inter_subset_left
          fun _ hs => hs.2.le)
        ((P none).flow.kernelFlowFrom (T none) (xs none) inter_subset_left
          fun _ hs => hs.2.le) ∅) atTop (𝓝 0) := by
  let S : Option ℕ → Set ℝ := fun o => (P o).times ∩ Iio (T o : ℝ)
  have hS : ∀ o, S o ⊆ (P o).times := fun _ => inter_subset_left
  let μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow := fun o =>
    (P o).flow.kernelFlowFrom (T o) (xs o) inter_subset_left fun _ hs => hs.2.le
  have hμ : ConjugateFlowConvergesWithinOnCompactsIn C S hS μ ∅ (S none) :=
    ConjugateFlowConvergesWithinOnCompactsIn.congr_flows (K := S none) hpt.2
      fun o => conjugateFlowFrom_dirac _ _ _ _ _
  have hlim := (h.mono (empty_subset J)).tendsto_fDistanceWithin_truncate_of_hull hI hS
    (fun _ _ hs _ ht' hst => ⟨hs, hst.trans_lt ht'.2⟩) hμ hT₁
    (hIoo.trans (P none).subset) (fun s hs => ⟨hIoo hs, hs.2⟩)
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
  have he : ((∅ : Set ℝ) ∩ S none) ∩ Icc a b = ∅ := by simp
  rw [he] at hlim
  exact hlim

end RicciFlow.Bamler.Structure
