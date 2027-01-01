/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box211EpsRegularity
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Pseudolocality.Kernel.SharedOutputConsumer

/-! # The pointed Nash entropy of a Subsection 2.3 limit is non-positive

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.622 (after `Thm_NN_pass_to_limit`:
"this implies that `𝒩_{x'_∞}(τ)` is still non-increasing in `τ`"), with Bamler I's `𝒩 ≤ 0`,
in the setting of Subsection 2.3 (`Thm_more_general_F_limit`, l.666–671).

* `NoncollapsedRFLimit.row_pointedNashEntropy_nonpos` (**proved**): the smooth pointed Nash
  entropies of the rows are `≤ 0` (`pointedNashEntropy_nonpos`).
* `NoncollapsedRFLimit.nash_nonpos_of_children` (**proved over the box #3 children**
  `Box210RowNashStatement`, `Box210IntrinsicConvergenceStatement`, `Box210NullEveryStatement`):
  `𝒩_x(τ) ≤ 0` for every limit point and `τ > 0`. If `t - τ` is not a limit time,
  `L.nash t x τ` is the junk value `0`; otherwise it is the limit of the rows' entropies along a
  converging sequence (Theorem 2.10), each `≤ 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- **The rows' smooth pointed Nash entropies are non-positive** (Bamler I): for times
`s < t` of `(-T_k, 0)`, `𝒩_{y,t}(t - s) ≤ 0`. -/
theorem row_pointedNashEntropy_nonpos (k : ℕ) {s t : ℝ}
    (hs : s ∈ limitTimes (L.toSmoothSeq.T k)) (ht : t ∈ limitTimes (L.toSmoothSeq.T k))
    (hst : s < t) (y : L.toSmoothSeq.M k) :
    pointedNashEntropy (L.g k) (L.K k) s t y ≤ 0 := by
  have hIcc : Icc s t ⊆ limitTimes (L.toSmoothSeq.T k) := (limitTimes_ordConnected _).out hs ht
  have hSol := (L.toSmoothSeq.isRicciFlowOn k).isSolutionOn_of_ordConnected
    (S := L.rowSolution k) (limitTimes_ordConnected _) hst hIcc
  have hK := L.toSmoothSeq.isKernel k s t hst hIcc
  have hg := RicciFlow.Pseudolocality.Kernel.metricFamilyLocallySmoothOn_of_ricciFlow
    ((L.toSmoothSeq.isRicciFlowOn k).mono hIcc)
  have h := pointedNashEntropy_nonpos (L.rowSolution k) hSol hK hg le_rfl
    (fun r hr => hIcc (Ioo_subset_Icc_self hr)) hIcc
    (τ := t - s) ⟨sub_pos.2 hst, le_rfl⟩ y
  rwa [sub_sub_cancel] at h

/-- **`𝒩_x(τ) ≤ 0` on the limit**, over the box #3 children (Theorem 2.10 in the Subsection 2.3
setting). -/
theorem nash_nonpos_of_children (hrow : Box210RowNashStatement)
    (hlim : Box210IntrinsicConvergenceStatement) (hnull : Box210NullEveryStatement)
    (t : L.limit.times) (x : L.flow.Slice t) {τ : ℝ} (hτ : 0 < τ) : L.nash t x τ ≤ 0 := by
  by_cases hb : (t : ℝ) - τ ∈ L.limit.times
  swap
  · exact (limitPointedNash_of_not_mem _ _ _ hb).le
  have hS := box210Setting L
  have hIn := L.pairFamily_nontrivial
  have key : ∀ z : L.flow.SpaceTime, ∀ hbz : (z.time : ℝ) - τ ∈ L.limit.times,
      L.nash z.time z.point τ ≤ 0 := by
    intro z hbz
    obtain ⟨X, rfl, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
      (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
      (fun k => (L.pairs_nontrivial (some k)).nonempty) hS.hConcentrated z
    have hlimk := hlim L hS hIn (fun o => (X o).time) (fun o => (X o).point) hconv τ hτ hbz
      (hnull L hS hIn (X none).time (X none).point _ hbz (sub_lt_self _ hτ))
    have hTt : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
      ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
    refine le_of_tendsto hlimk ?_
    filter_upwards [eventually_sub_sq_mem_times hS X hbz hTt hτ.le] with k hk
    rw [hrow L k (X (some k)) τ hτ hk.1 hk.2]
    exact L.row_pointedNashEntropy_nonpos k ((L.pairs (some k)).subset hk.1)
      ((L.pairs (some k)).subset (X (some k)).time.2) (sub_lt_self _ hτ) _
  exact key ⟨t, x⟩ hb

end NoncollapsedRFLimit

end RicciFlow.Bamler.Structure
