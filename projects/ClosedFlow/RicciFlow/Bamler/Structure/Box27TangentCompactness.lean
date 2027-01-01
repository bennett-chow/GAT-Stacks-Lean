/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27Tangent
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSubseq
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitNonempty
import RicciFlow.Bamler.MetricFlow.PairFutureContinuousVaryingFull
import RicciFlow.Bamler.MetricFlow.PairConvergenceUniqueness
import RicciFlow.Bamler.MetricFlow.PairIntrinsicSymmetry

/-! # `𝔽`-compactness of Subsection 2.3 row sequences with `T_∞ = ∞`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Subsection 2.3 (l.643–662); Bamler II,
Theorem 7.6 (`Thm_compactness_CF_conv_fut_cont`, in the corrected varying-interval form
`exists_futureContinuous_limit_of_varying_intervals`).

`box27TangentCompactness` proves `Box27TangentCompactnessStatement`:

* every row pair is fully defined over `(-T_i, 0)`, `H_n`-concentrated
  (`isHConcentrated_metricFlowOfRicciFlowOn`) and has left-limit variance `0` at `0`
  (`SmoothSeq.leftVarianceLimsup_zero`, from `Var(μ_{i,t}) → 0` and compact slices), so it lies
  in the class `F^∅_{(-T_i, 0)}(H_n, 0, 1, 1)` of Definition 7.1;
* the intervals `(-T_i, 0)` converge to `(-∞, 0)` since `T_i → ∞`, so the varying-interval
  Theorem 7.6 gives one subsequence, a future continuous `H_n`-concentrated limit fully defined
  over `(-∞, 0)` and one correspondence with convergence on compact time-intervals;
* this packages into `NoncollapsedRFLimit n Y'_0 τ'_0 ∞` with rows `S.comp φ`, and the window
  distances are bounded by the within-distances (`fDistance_restrict_le_fDistanceWithin`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- `sup (-T, 0) = 0` for `T > 0`. -/
theorem sSup_limitTimes {T : ℝ≥0∞} (hT : 0 < T) : sSup (limitTimes T) = 0 := by
  obtain ⟨r, -, hr0, hrT⟩ := ENNReal.lt_iff_exists_real_btwn.mp hT
  have hr : 0 < r := ENNReal.ofReal_pos.mp hr0
  have hmem : ∀ s : ℝ, -r < s → s < 0 → s ∈ limitTimes T := fun s h1 h2 =>
    ⟨h2, (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hrT⟩
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨-(r / 2), hmem _ (by linarith)
    (by linarith)⟩ (fun s hs => hs.1.le) fun w hw => ?_
  refine ⟨max (w / 2) (-(r / 2)), hmem _ (lt_max_of_lt_right (by linarith))
    (max_lt (by linarith) (by linarith)), lt_max_of_lt_left (by linarith)⟩

namespace SmoothSeq

variable {n : ℕ} [NeZero n] (S : SmoothSeq n)

/-- The extended variance of a row probability is the real variance (the slices are compact). -/
theorem variance_eq_ofReal (i : ℕ) (t : limitTimes (S.T i)) :
    (S.μ i).variance t =
      ENNReal.ofReal (RicciFlow.Bamler.Structure.metricVariance ((S.μ i).probability t)) := by
  have : CompactSpace ((S.rowFlow i).Slice t) := RiemannianSlice.instCompactSpace (S.g i t)
  obtain ⟨D, hD⟩ :=
    Metric.isBounded_iff.1 (isCompact_univ (X := (S.rowFlow i).Slice t)).isBounded
  set X := (S.rowFlow i).Slice t
  set ν := (S.μ i).probability t
  have hfin : MeasureTheory.metricVariance (ν : Measure X) ν ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal D ^ 2)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ?_
    unfold MeasureTheory.metricVariance
    calc ∫⁻ x : X, ∫⁻ y : X, edist x y ^ 2 ∂(ν : Measure X) ∂(ν : Measure X)
        ≤ ∫⁻ _x : X, ∫⁻ _y : X, ENNReal.ofReal D ^ 2 ∂(ν : Measure X) ∂(ν : Measure X) :=
          lintegral_mono fun x => lintegral_mono fun y => by
            rw [edist_dist]
            exact pow_le_pow_left₀ bot_le
              (ENNReal.ofReal_le_ofReal (hD (mem_univ x) (mem_univ y))) 2
      _ = ENNReal.ofReal D ^ 2 := by
        rw [lintegral_const, lintegral_const, measure_univ, mul_one, mul_one]
  rw [NonemptyWitness.structureVariance_eq ν hfin, ENNReal.ofReal_toReal hfin]
  rfl

/-- **The left-limit variance of a row at `0` vanishes**: `lim_{t ↗ 0} Var(μ_{i,t}) = 0`. -/
theorem leftVarianceLimsup_zero (i : ℕ) : (S.μ i).leftVarianceLimsup 0 = 0 := by
  let l := comap (Subtype.val : limitTimes (S.T i) → ℝ) (𝓝[<] (0 : ℝ))
  change l.limsup (S.μ i).variance = 0
  by_cases hl : l = ⊥
  · rw [hl]
    simp
  · have : NeBot l := ⟨hl⟩
    have ht : Tendsto (S.μ i).variance l (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal (S.variance_tendsto i)
      rw [ENNReal.ofReal_zero] at h
      exact h.congr fun t => (S.variance_eq_ofReal i t).symm
    exact ht.limsup_eq

/-- **The row pairs lie in `F^∅_{(-T_i, 0)}(H_n, 0, b, r)`** (Bamler II, Definition 7.1). -/
theorem pair_compactnessBounds (i : ℕ) {b : ℝ → ℝ} {r : ℝ} :
    (S.pair i).CompactnessBounds ∅ (bamlerHn n) 0 b r := by
  have hH := isHConcentrated_metricFlowOfRicciFlowOn (limitTimes_ordConnected (S.T i))
    (S.isRicciFlowOn i) (S.isKernel i)
  rw [finrank_euclideanSpace_fin] at hH
  refine compactnessBounds_ofConjugateHeatFlowSupport_of_leftVarianceLimsup (S.μ i)
    (empty_subset _) hH (fun h => absurd h (notMem_empty _)) fun _ => ?_
  rw [sSup_limitTimes (S.T_pos i), S.leftVarianceLimsup_zero i]
  exact bot_le

end SmoothSeq

/-- **`𝔽`-compactness of Subsection 2.3 row sequences with `T_∞ = ∞`**
(`Box27TangentCompactnessStatement`; Bamler II, Theorem 7.6, varying-interval form). -/
theorem box27TangentCompactness : Box27TangentCompactnessStatement := by
  intro n _ S Y₀' τ₀' hT hτ hτT hnc
  have hsup0 : sSup (limitTimes ⊤) = 0 := sSup_limitTimes ENNReal.zero_lt_top
  have hmem : ∀ t, t ∈ limitTimes ⊤ ↔ ∀ᶠ i in atTop, t ∈ limitTimes (S.T i) := by
    intro t
    constructor
    · intro ht
      filter_upwards [hT.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := -t)))] with i hi
      exact ⟨ht.1, hi⟩
    · intro ht
      obtain ⟨i, hi⟩ := ht.exists
      exact ⟨hi.1, ENNReal.ofReal_lt_top⟩
  have hempty : limitTimes ⊤ ∩ {sSup (limitTimes ⊤)} = ∅ := by
    rw [hsup0]
    exact eq_empty_of_forall_notMem fun t ht => (lt_irrefl (0 : ℝ)) (ht.2 ▸ ht.1.1)
  obtain ⟨φ, hφ, -, -, -, R, hR, hRfc, hRb, -, -, C, -, -, -, hconv, -⟩ :=
    exists_futureContinuous_limit_of_varying_intervals
      (I := fun i => limitTimes (S.T i)) (Iinf := limitTimes ⊤)
      (H := bamlerHn n) (V := 0) (b := fun _ => 1) (r := 1)
      (fun i => limitTimes_ordConnected (S.T i)) (limitTimes_ordConnected ⊤)
      ⟨0, fun _ ht => ht.1.le⟩ (fun i t ht => by rw [hsup0]; exact ht.1.le) hmem
      zero_lt_one (fun _ _ => zero_lt_one) S.pair
      (fun i => isFullyDefinedOn_ofConjugateHeatFlowSupport _ subset_rfl)
      (fun i => hempty ▸ S.pair_compactnessBounds i)
  let L' : NoncollapsedRFLimit n Y₀' τ₀' ⊤ :=
    { toSmoothSeq := S.comp φ
      Tinf_pos := ENNReal.zero_lt_top
      T_tendsto := hT.comp hφ.tendsto_atTop
      limit := R
      fullyDefined := hR.ge
      futureContinuous := hRfc
      hConcentrated := (hRb ∅ (empty_subset _)).concentrated
      C := C
      J := ∅
      converges := hconv
      τ₀_pos := hτ
      τ₀_lt := fun i => hτT (φ i)
      noncollapsed := fun i => hnc (φ i) }
  refine ⟨L', φ, hφ, fun a b hab hb ε hε => ?_⟩
  obtain ⟨hnull, -, hlim⟩ := hconv a b (Icc_subset_limitTimes_top hb)
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with k hk h'
  have h1 := fDistance_restrict_le_fDistanceWithin (J := ∅)
    (varyingFamily (I := (fun i => limitTimes (S.T i)) ∘ φ) (fun i => S.pair (φ i)) R) C k h'
    (Icc_subset_limitTimes_top hb) hnull
  rw [fDistance_comm, ← empty_inter (Icc a b)]
  exact h1.trans_lt hk

end RicciFlow.Bamler.Structure
