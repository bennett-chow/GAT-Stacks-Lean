/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27Diagonal
import RicciFlow.Bamler.Structure.Box210
import RicciFlow.Bamler.Structure.NashSupportRowIdentityBox210
import RicciFlow.Bamler.Structure.NashEntropyConvergence
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-! # The uniform lower bound of the row entropies at small scales

`Box27DiagonalNashLowerStatement` (`Box27Diagonal.lean`) is proved here over the box #3
children `Box210IntrinsicConvergenceStatement` and `Box210NullEveryStatement` (Bamler III,
Theorem 2.10, `Thm_NN_in_limit` (a), l.5251, with `ν_{x;s}(𝒮*) = 0`, l.608), as
`box27DiagonalNashLower_of_children`.

* `SmoothSeq.pointedNashEntropy_le_of_le`: on a smooth row, `σ ↦ 𝒩_{y,t}(σ)` is non-increasing
  (Bamler I; pinned `pointedNashEntropy_antitoneOn_scale`, read on the closed slab
  `[t - σ', t]` of the row).
* The bound: fix `σ₁ = t - s` for a limit time `s < t`; Theorem 2.10 at `σ₁` and the row
  identity `box210RowNash` give `𝒩_{x_j}(σ₁) ≥ 𝒩_x(σ₁) - 1` for large `j`, and monotonicity
  extends it to every `σ ∈ (0, σ₁]`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal Manifold

namespace RicciFlow.Bamler.Structure

namespace SmoothSeq

variable {n : ℕ} [NeZero n] (S : SmoothSeq n)

/-- **Monotonicity of the pointed Nash entropy of a row in the scale** (Bamler I; pinned
`pointedNashEntropy_antitoneOn_scale`): for `0 < σ ≤ σ'` with `t - σ'` a row time,
`𝒩_{y,t}(σ') ≤ 𝒩_{y,t}(σ)`. -/
theorem pointedNashEntropy_le_of_le (j : ℕ) {t σ σ' : ℝ} (ht : t ∈ limitTimes (S.T j))
    (hσ : 0 < σ) (hσσ' : σ ≤ σ') (hs : t - σ' ∈ limitTimes (S.T j)) (y : S.M j) :
    pointedNashEntropy (S.g j) (S.K j) (t - σ') t y ≤
      pointedNashEntropy (S.g j) (S.K j) (t - σ) t y := by
  have hlt : t - σ' < t := by linarith
  have hslab : Icc (t - σ') t ⊆ limitTimes (S.T j) := (limitTimes_ordConnected _).out hs ht
  let D := DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closed (t - σ') t hlt.le
  let Sol : DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := 𝓡 n) (M := S.M j) D :=
    ⟨⟨S.g j⟩⟩
  have hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn Sol.base.metric D.carrier :=
    (S.isRicciFlowOn j).mono hslab
  have hSol := hflow.isSolutionOn_of_ordConnected ordConnected_Icc hlt subset_rfl
  have hK := S.isKernel j (t - σ') t hlt hslab
  have hg : MetricFamilyLocallySmoothOn (S.g j) (t - σ') t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn (S.isRicciFlowOn j).metric_local_extension
      hslab
  have hn : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    exact NeZero.pos n
  have hA := pointedNashEntropy_antitoneOn_scale Sol hSol hK hg le_rfl (fun _ h => h)
    subset_rfl hn y
  exact hA ⟨hσ, by linarith⟩ ⟨hσ.trans_le hσσ', by linarith⟩ hσσ'

end SmoothSeq

/-- **The uniform lower bound of the row entropies at small scales**
(`Box27DiagonalNashLowerStatement`), over the box #3 children. -/
theorem box27DiagonalNashLower_of_children (hlim : Box210IntrinsicConvergenceStatement)
    (hnull : Box210NullEveryStatement) : Box27DiagonalNashLowerStatement := by
  intro n _ Y₀ τ₀ Tinf L X hconv
  have hS := box210Setting L
  have hIn := L.pairFamily_nontrivial
  have ht : ((X none).time : ℝ) ∈ limitTimes Tinf := L.limit.subset (X none).time.2
  obtain ⟨s, hs, hst⟩ := limitTimes_leftOpen Tinf _ ht
  set σ₁ : ℝ := ((X none).time : ℝ) - s with hσ₁def
  have hσ₁ : 0 < σ₁ := by linarith
  have hb : ((X none).time : ℝ) - σ₁ ∈ L.limit.times := by
    rw [hσ₁def, sub_sub_cancel]
    exact L.fullyDefined hs
  have hTt : Tendsto (fun j => ((X (some j)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have hlimk := hlim L hS hIn (fun o => (X o).time) (fun o => (X o).point) hconv σ₁ hσ₁ hb
    (hnull L hS hIn (X none).time (X none).point _ hb (sub_lt_self _ hσ₁))
  refine ⟨σ₁, hσ₁, 1 - L.nash (X none).time (X none).point σ₁, ?_⟩
  filter_upwards [hlimk.eventually (lt_mem_nhds (sub_one_lt _)),
    eventually_sub_sq_mem_times hS X hb hTt hσ₁.le] with j hj ⟨hmem, hbelow⟩ σ hσ
  rw [box210RowNash L j (X (some j)) σ₁ hσ₁ hmem hbelow] at hj
  have hmono := L.toSmoothSeq.pointedNashEntropy_le_of_le j
    ((L.pairs (some j)).subset (X (some j)).time.2) hσ.1 hσ.2 ((L.pairs (some j)).subset hmem)
    (X (some j)).point.val
  change _ ≤ pointedNashEntropy (L.g j) (L.K j) _ _ _
  linarith

end RicciFlow.Bamler.Structure
