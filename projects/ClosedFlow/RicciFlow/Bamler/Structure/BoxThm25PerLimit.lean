/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPerLimitNull
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRowMass
import RicciFlow.Checks.ClaudeC.NoncollapsedRFLimitStatements001

/-! # ConeALE box #6 (`bamStruct_thm_2_5`, `ℛ ⊆ ℛ*`) over the per-limit leaves

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.5 (`Thm_R_RR_star_intro`, l.534)
in the setting of Subsection 2.3 (l.666–671), via `Cor_RRstar_RR` (l.5264) and
`Thm_NN_in_limit` (a), (c) (l.5245).

The proof of `noncollapsedRFLimitSubseqSmoothSubset_of_perLimit` uses the hypothesis
`z ∈ ℛ*(κ)` only to get `z ∈ ℛ`. `regularPart_isSmoothAt_of_perLimit` is that proof started
from `x ∈ ℛ`: the small-scale Nash entropy at `x` is taken on a subsequence limit
`L.subseq κ₀` under ITS null condition, transferred to the rows by Theorem 15.45(a) on
subsequences of subsequences (each under its own null condition), and the rows carry charts by
Bamler I, Theorem 10.2. This gives `x ∈ ℛ*(L)` in the form of box #6.

`bamStruct_thm_2_5_of_perLimit` closes box #6 over the leaves of `perLimit_composite` without
the singular cover. Not used: `Box210NullEveryStatement`, the unprimed
`LimitNashSmallScaleRegularStatement`, `LimitNashLocalGaussianStatement`,
`LimitNashCenterBallGaussianStatement`, the radius and Nash transfers,
`NoncollapsedRFLimitStarCoverStatement` and `NoncollapsedRFLimitSubseqSmoothSubsetStatement`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **`ℛ ⊆ ℛ*` over the per-limit children** (the core of
`noncollapsedRFLimitSubseqSmoothSubset_of_perLimit`, started from `x ∈ ℛ`). -/
theorem regularPart_isSmoothAt_of_perLimit
    (hcov : NoncollapsedRFLimitSubseqStarCoverUnifStatement)
    (hmass : NoncollapsedRFLimitPoleMassStatement)
    (hrow : Box210RowNashStatement) (hlim : Box210IntrinsicConvergenceStatement)
    (hsmall : ∀ (n : ℕ) [NeZero n], LimitNashSmallScaleRegularAtStatement n) :
    BamStructBoxes.bamStruct_thm_2_5_Statement := by
  intro n _ Y₀ τ₀ Tinf L _ _ _ z hzreg
  have hS := L.toSetting (empty_subset L.J)
  have htL : (z.time : ℝ) ∈ limitTimes Tinf := L.limit.subset z.time.2
  obtain ⟨ε, hε, -, hmod⟩ :=
    exists_entropy_regularity_scale_model.{0} (E := EuclideanSpace ℝ (Fin n))
  obtain ⟨s, hs, hst⟩ := L.pairs_index_leftOpen none _ htL
  have hs' : s ∈ L.limit.times := L.fullyDefined hs
  -- the scale, from the small-scale Nash entropy of a subsequence limit with its null condition
  obtain ⟨κ₀, hκ₀, hnull₀⟩ := exists_nullAt_subseq hcov hmass L
  obtain ⟨τ, hτ, hτδ, hτN⟩ :=
    hsmall n (L.subseq κ₀ hκ₀) hnull₀ z hzreg (ε / 2) (half_pos hε) _ (sub_pos.2 hst)
  have hτN' : -(ε / 2) ≤ L.nash z.time z.point τ := hτN
  let r : ℝ := Real.sqrt τ
  have hr : 0 < r := Real.sqrt_pos.2 hτ
  have hr2 : r ^ 2 = τ := Real.sq_sqrt hτ.le
  have hbase : (z.time : ℝ) - r ^ 2 ∈ L.limit.times :=
    L.ordConnected.out hs' z.time.2 ⟨by rw [hr2]; linarith, by rw [hr2]; linarith⟩
  have hlt : -ε < L.nash z.time z.point (r ^ 2) := by
    rw [hr2]
    linarith
  obtain ⟨X, rfl, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (L.pairs_nontrivial (some k)).nonempty) hS.hConcentrated z
  have hsubN : ∀ᶠ k in atTop, -ε < limitPointedNash
      (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow n (X (some k)) (r ^ 2) := by
    refine Filter.eventually_of_forall_strictMono_exists fun φ hφ => ?_
    let L' := L.subseq φ hφ
    obtain ⟨ψ, hψ, hnull''⟩ := exists_nullAt_subseq hcov hmass L'
    let L'' := L'.subseq ψ hψ
    let X'' := L'.subseqPoint ψ hψ (L.subseqPoint φ hφ X)
    have hX'' := L'.pointConvergesWithin_subseq ψ hψ _
      (L.pointConvergesWithin_subseq φ hφ X hconv)
    have hT := hlim L'' (L''.toSetting (empty_subset _)) L''.pairs_nontrivial
      (fun o => (X'' o).time) (fun o => (X'' o).point) hX'' (r ^ 2) (pow_pos hr 2) hbase
      (hnull'' (L''.toSetting (empty_subset _)) L''.pairs_nontrivial (X none).time
        (X none).point _ hbase (sub_lt_self _ (pow_pos hr 2)))
    exact ⟨ψ, hψ, hT.eventually (lt_mem_nhds hlt)⟩
  have hTt : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have ht0 : ((X none).time : ℝ) < 0 := htL.1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  let ρ : ℝ := min (ε * r / (2 * n)) (min r (min 1 (-((X none).time : ℝ) / 2)))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min hr (lt_min one_pos (by linarith)))
  have hρ1 : ρ ≤ ε * r / (2 * n) := min_le_left _ _
  have hρr : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 : ρ ≤ -((X none).time : ℝ) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρsq : ρ ^ 2 < -((X none).time : ℝ) := by nlinarith
  have hnρ : (n : ℝ) * ρ < ε * r := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).1 hρ1
    nlinarith [mul_pos hε hr]
  refine isSmoothAt_of_eventually_chart_bounds X hconv (limitTimes_exists_gt htL) hρ
    (by have := noncollapseVolumeConstant_pos n; positivity : (0 : ℝ) <
      noncollapseVolumeConstant n * Real.exp (-ε) * (ρ / 2) ^ n) ?_
  filter_upwards [eventually_sub_sq_mem_times hS X hbase hTt (sq_nonneg r), hsubN,
    hTt.eventually (eventually_lt_nhds
      (show ((X none).time : ℝ) < -ρ ^ 2 by linarith))] with k hk hkN hk2
  have hrowk := hrow L k (X (some k)) (r ^ 2) (pow_pos hr 2) hk.1 hk.2
  have hlow : ((X (some k)).time : ℝ) - r ^ 2 ∈ limitTimes (L.toSmoothSeq.T k) :=
    (L.pairs (some k)).subset hk.1
  have htk : ((X (some k)).time : ℝ) ∈ limitTimes (L.toSmoothSeq.T k) :=
    (L.pairs (some k)).subset (X (some k)).time.2
  have hslab : Icc (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ⊆
      limitTimes (L.toSmoothSeq.T k) :=
    (limitTimes_ordConnected _).out hlow htk
  have hNk : -ε ≤ pointedNashEntropy (L.g k) (L.K k) (((X (some k)).time : ℝ) - r ^ 2)
      (X (some k)).time (L.rowPoint k (X (some k))) := by
    have := hkN.le
    rw [hrowk] at this
    exact this
  have hrad : ENNReal.ofReal (ε * r) ≤ L.rowRadius k (X (some k)) :=
    hmod (L.toSmoothSeq.M k) (L.rowTimeInterval k) (L.rowSolution k)
      (limitTimes_ordConnected _) interior_subset (L.toSmoothSeq.isRicciFlowOn k) (L.K k)
      (L.toSmoothSeq.isKernel k) _ _ r hr hslab hNk
  have hcurv : ENNReal.ofReal ((n : ℝ) * ρ) < L.rowRadius k (X (some k)) :=
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hε hr)).2 hnρ).trans_le hrad
  have hwin : Icc (((X (some k)).time : ℝ) - ρ ^ 2) ((X (some k)).time + ρ ^ 2) ⊆
      limitTimes (L.toSmoothSeq.T k) := by
    intro y hy
    have hρr2 : ρ ^ 2 ≤ r ^ 2 := by nlinarith
    refine ⟨by linarith [hy.2], ?_⟩
    exact (ENNReal.ofReal_le_ofReal (by linarith [hy.1])).trans_lt hlow.2
  exact L.exists_rowRegularChart k (X (some k)) hρ (by linarith) hcurv hslab hwin hNk

/-- **ConeALE box #6 over the per-limit leaves**: the leaves of `perLimit_composite` without the
singular cover. -/
theorem bamStruct_thm_2_5_of_perLimit
    (hcov : NoncollapsedRFLimitSubseqStarCoverUnifStatement)
    (hrn : NoncollapsedRFLimitRowNashStatement)
    (hrow : Box210RowNashStatement) (hlim : Box210IntrinsicConvergenceStatement)
    (hfloor : ∀ (n : ℕ) [NeZero n], LimitNashStarFloorStatement n)
    (hexp : ∀ (n : ℕ) [NeZero n], LimitNashStarExpMomentStatement n)
    (hball : ∀ (n : ℕ) [NeZero n], LimitNashCenterBallGaussianAtStatement n)
    (hdim : NoncollapsedRFLimitRegularDimensionAtStatement) :
    BamStructBoxes.bamStruct_thm_2_5_Statement :=
  regularPart_isSmoothAt_of_perLimit hcov (noncollapsedRFLimitPoleMass_of_nash hrn) hrow hlim
    fun n _ => limitNashSmallScaleRegularAt_of_children
      (limitNashKernelFloorAt_of_children (n := n) box210Setting (hfloor n) (hexp n))
      (limitNashLocalGaussianAt_of_child (hball n)) hdim

end RicciFlow.Bamler.Structure
