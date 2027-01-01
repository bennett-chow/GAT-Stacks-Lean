/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box211NashNonpos
import RicciFlow.Bamler.Entropy.NashDoubling

/-! # Theorem 15.45(c), lower half, in the setting of Subsection 2.3

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (c) (l.5256,
proof l.5306–5323), along the given sequence by `Cor_RRstar_RR` (l.5264), in the setting of
Subsection 2.3 by `Thm_more_general_F_limit` (l.666–671).

`Box211NashLowerStatement` (the Subsection 2.3 form of `NashSmallScaleLowerBoundStatement`) is
proved in `box211NashLower_of_children` over Lane C's `RFLimitNashTransferStatement n`
(`BoxThm25.lean`) and the box #3 children `Box210RowNashStatement`,
`Box210IntrinsicConvergenceStatement`: the transfer gives one scale `r` with
`𝒩_{x_k,t_k}(r²) ≥ -ε/2` for large `k`; the smooth entropies are non-increasing in the scale
(`pointedNashEntropy_antitoneOn_scale`), so `𝒩_{x_k,t_k}(r'²) ≥ -ε/2` for every `r' ≤ r`; and
Theorem 15.45(a) passes this to `𝒩_x(r'²)` at every good scale `r' < r`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Theorem 15.45(c), lower half, at regular points, in the Subsection 2.3 setting**
(Bamler III, `Thm_NN_in_limit` (c), l.5256, proof l.5306–5323; along the given sequence by
`Cor_RRstar_RR`, l.5264; in the Subsection 2.3 setting by `Thm_more_general_F_limit`). The
Subsection 2.3 form of `NashSmallScaleLowerBoundStatement`: at a regular limit point `x ∈ 𝒳_t`,
for every `ε > 0` there is `δ > 0` such that every `r ∈ (0, δ)` with `t - r²` a limit time and
`ν_{x; t - r²}(𝒮*) = 0` has `𝒩_x(r²) ≥ -ε`. Proved over children in
`box211NashLower_of_children`. -/
def Box211NashLowerStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (t : L.limit.times) (x : L.flow.Slice t), (⟨t, x⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      ∀ hbase : (t : ℝ) - r ^ 2 ∈ L.limit.times,
        L.flow.kernel ⟨_, hbase⟩ t (sub_le_self _ (sq_nonneg r)) x
            {y | (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∉
              smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
        -ε ≤ L.nash t x (r ^ 2)

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- **The rows' smooth pointed Nash entropies are non-increasing in the scale** (Bamler I): if
`[t - r², t] ⊆ (-T_k, 0)` and `0 < r' ≤ r`, then `𝒩_{y,t}(r'²) ≥ 𝒩_{y,t}(r²)`. -/
theorem row_pointedNashEntropy_anti (k : ℕ) {t r r' : ℝ} (hr' : 0 < r') (hrr : r' ≤ r)
    (hslab : Icc (t - r ^ 2) t ⊆ limitTimes (L.toSmoothSeq.T k)) (y : L.toSmoothSeq.M k) :
    pointedNashEntropy (L.g k) (L.K k) (t - r ^ 2) t y ≤
      pointedNashEntropy (L.g k) (L.K k) (t - r' ^ 2) t y := by
  have hr : 0 < r := hr'.trans_le hrr
  have hst : t - r ^ 2 < t := sub_lt_self _ (pow_pos hr 2)
  have hSol := (L.toSmoothSeq.isRicciFlowOn k).isSolutionOn_of_ordConnected
    (S := L.rowSolution k) (limitTimes_ordConnected _) hst hslab
  have hK := L.toSmoothSeq.isKernel k _ _ hst hslab
  have hg := RicciFlow.Pseudolocality.Kernel.metricFamilyLocallySmoothOn_of_ricciFlow
    ((L.toSmoothSeq.isRicciFlowOn k).mono hslab)
  have hn : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.pos_of_ne_zero (NeZero.ne n)
  have hm := pointedNashEntropy_antitoneOn_scale (L.rowSolution k) hSol hK hg le_rfl
    (fun s hs => hslab (Ioo_subset_Icc_self hs)) hslab hn y
  have hsq : r' ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr'.le hrr 2
  have h1 : r ^ 2 ∈ Ioc (0 : ℝ) (t - (t - r ^ 2)) := ⟨pow_pos hr 2, by rw [sub_sub_cancel]⟩
  have h2 : r' ^ 2 ∈ Ioc (0 : ℝ) (t - (t - r ^ 2)) :=
    ⟨pow_pos hr' 2, by rw [sub_sub_cancel]; exact hsq⟩
  exact hm h2 h1 hsq

end NoncollapsedRFLimit

/-- **Theorem 15.45(c), lower half, over Lane C's Nash transfer and Theorem 15.45(a).** -/
theorem box211NashLower_of_children (htr : ∀ (n : ℕ) [NeZero n], RFLimitNashTransferStatement n)
    (hrow : Box210RowNashStatement) (hlim : Box210IntrinsicConvergenceStatement) :
    Box211NashLowerStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn
  have key : ∀ z : L.flow.SpaceTime, z ∈ L.flow.regularPart →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
        ∀ hbase : (z.time : ℝ) - r ^ 2 ∈ L.limit.times,
          L.flow.kernel ⟨_, hbase⟩ z.time (sub_le_self _ (sq_nonneg r)) z.point
              {y | (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∉
                smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
          -ε ≤ L.nash z.time z.point (r ^ 2) := by
    intro z hz ε hε
    obtain ⟨X, rfl, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
      (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
      (fun k => (L.pairs_nontrivial (some k)).nonempty) hS.hConcentrated z
    obtain ⟨δ, hδ, hev⟩ := htr n L X hz hconv (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun r hr hrδ hbase hnull => ?_⟩
    have hlimk := hlim L hS hIn (fun o => (X o).time) (fun o => (X o).point) hconv (r ^ 2)
      (pow_pos hr 2) hbase hnull
    have hTt : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
      ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
    refine ge_of_tendsto hlimk ?_
    filter_upwards [eventually_sub_sq_mem_times hS X hbase hTt (sq_nonneg r), hev]
      with k hk hkδ
    rw [hrow L k (X (some k)) (r ^ 2) (pow_pos hr 2) hk.1 hk.2]
    have := L.row_pointedNashEntropy_anti k hr hrδ.le hkδ.1 (L.rowPoint k (X (some k)))
    have h2 := hkδ.2
    change -(ε / 2) ≤ pointedNashEntropy (L.g k) (L.K k) (((X (some k)).time : ℝ) - δ ^ 2)
      (X (some k)).time (L.rowPoint k (X (some k))) at h2
    change -ε ≤ pointedNashEntropy (L.g k) (L.K k) (((X (some k)).time : ℝ) - r ^ 2)
      (X (some k)).time (L.rowPoint k (X (some k)))
    linarith
  intro t x hx
  exact key ⟨t, x⟩ hx

end RicciFlow.Bamler.Structure
