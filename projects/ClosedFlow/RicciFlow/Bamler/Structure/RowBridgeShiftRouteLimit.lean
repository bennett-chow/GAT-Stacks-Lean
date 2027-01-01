/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowBridgeShiftRoute
import RicciFlow.Bamler.Structure.RowBridgeLimitFutureContinuous
import RicciFlow.Bamler.MetricFlow.PairConvergenceRealizationCompact
import RicciFlow.Bamler.MetricFlow.PairConvergenceUniqueness
import RicciFlow.Bamler.MetricFlow.PairQuotientDistance
import RicciFlow.Bamler.MetricFlow.PairIntrinsicTriangle
import RicciFlow.Bamler.MetricFlow.EuclideanFlowTangent

/-! # The row bridge along the row points of Lemma 19.1

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Lemma 19.1 (`Lem_slight_timeshift`,
l.7380–7391), the reduction paragraph after it (l.7393) and the extension `𝒳_0 = {x_max}` of
Subsection 2.3 (l.647–648); Bamler II, arXiv:2003.07708v2, Theorem 6.6 ("`𝔽`-convergence on
compact time-intervals implies convergence within a correspondence").

`rowBridgeTimeShiftLimit_of_shiftRoute` proves the add-only sibling
`RowBridgeTimeShiftLimitStatement` (hence the row bridge,
`noncollapsedRFLimitRowBridge_of_shiftRoute`) over two children only:

* `RowBridgeShiftKernelStatement` (`RowBridgeShiftRoute.lean`): Lemma 19.1, last display, for
  one row;
* `RowBridgeLimitVarianceStatement` (`RowBridgeLimitChildren.lean`, shared):
  `Var(μ_{∞,t}) ≤ H_n |t|`.

It does not use the arbitrary-`t'` statements `RowBridgeLimitStatement` and
`RowBridgeLimitConvergenceStatement`. Proved here, with no further children:

* `RowBridgeIdentification.toAEIsometry`, `fDistance_limit_restrict_eq_zero`: the
  identification makes `L.limit` and `R` almost-always isometric on `(-∞, 0)`;
* `eventually_fDistanceOn_bridgeRows_le`: on `[a, b] ⊆ (-∞, 0]` the slab pairs are eventually
  `𝔽`-close to `R`: the triangle inequality through the row pairs `(g_i, μ_i)` (shifted kernel
  closeness, then `𝔽`-convergence within `L.C`, Bamler II Lemma 6.4) on `[a₀, -η]`, and the
  missing strip `(-η, 0]` costs `√η` (`fDistanceOn_le_add_sqrt`);
* `rowBridgeShiftConvergence`: one complete separable correspondence realizes the convergence
  (`exists_convergesWithinOnCompacts`, Bamler II Theorem 6.6), with `φ = id`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}

/-! ## The identification is an almost-always isometry -/

/-- The identification of `R_{<0}` with `L.limit`, as an almost-always isometry from `L.limit`
onto `R` restricted to `(-∞, 0)`, defined at every time of `L`. -/
def RowBridgeIdentification.toAEIsometry {L : NoncollapsedRFLimit n Y₀ τ₀ ⊤}
    {R : MetricFlowPair.{0} (Iic (0 : ℝ))} (ι : RowBridgeIdentification L R) :
    AEIsometry L.limit (R.restrict NoncollapsedRFLimit.limitTimes_top_subset_Iic) :=
  aeIsometryOfFlowIsometry L.limit R NoncollapsedRFLimit.limitTimes_top_subset_Iic ι.subset
    ι.iso.symm fun t => by
      have h := congrArg (fun m => Measure.map (ι.iso.slice t).symm m) (ι.map_probability t)
      erw [Measure.map_map (ι.iso.slice t).symm.continuous.measurable
        (ι.iso.slice t).continuous.measurable, IsometryEquiv.symm_comp_self,
        Measure.map_id] at h
      exact h.symm

/-- **`L.limit` and `R` agree on windows of `(-∞, 0)`**: through the identification, their
restrictions to a window `W ⊆ (-∞, 0)` have `𝔽`-distance `0`. -/
theorem fDistance_limit_restrict_eq_zero {L : NoncollapsedRFLimit n Y₀ τ₀ ⊤}
    {R : MetricFlowPair.{0} (Iic (0 : ℝ))} (ι : RowBridgeIdentification L R) {W : Set ℝ}
    (h₁ : W ⊆ limitTimes ⊤) (h₂ : W ⊆ Iic (0 : ℝ)) :
    fDistance (L.limit.restrict h₁) (R.restrict h₂) ∅ = 0 := by
  let e := (ι.toAEIsometry.restrictWindow h₁ h₁).trans
    (restrictRestrictIsometry R NoncollapsedRFLimit.limitTimes_top_subset_Iic h₁)
  exact IsAEIsometricOn.fDistance_eq_zero ⟨e, empty_subset _⟩

/-! ## The slab pairs approach `R` -/

namespace NoncollapsedRFLimit

/-- The translated slab of a bridge row is `[-εₖ⁻¹, 0]`. -/
theorem bridgeRows_shiftStart (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤) (Y : ℝ) (σ : ℕ → ℕ)
    (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)) (ε : ℕ → ℝ)
    (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
    (hwin : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
      limitTimes (L.toSmoothSeq.T (σ k)))
    (hent : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
      (t' (σ k)) (x' (σ k)).val) (k : ℕ) :
    (L.bridgeRows Y σ t' x' ε hε hwin hent k).shiftStart = -(ε k)⁻¹ := by
  change splittingStart 0 (ε k) 1 = _
  simp [splittingStart]

/-- **The slab pairs are eventually `𝔽`-close to `R` on `[a, b] ⊆ (-∞, 0]`.** With
`a₀ = min a (-1)` and `η = d²`: on `[a₀, -η]` the triangle inequality through the row pair
`(g_{σ k}, μ_{σ k})` and `L.limit` gives `d + d + 0` (shifted kernel closeness; convergence
within `L.C`, Bamler II Lemma 6.4; the identification), and the strip `(-η, 0]` costs
`√η = d`. -/
theorem eventually_fDistanceOn_bridgeRows_le (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤)
    (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)) (hclose : L.ShiftedKernelClose t' x')
    (Y : ℝ) (σ : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
    (hwin : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
      limitTimes (L.toSmoothSeq.T (σ k)))
    (hent : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
      (t' (σ k)) (x' (σ k)).val)
    (hσ : StrictMono σ) (hεt : Tendsto ε atTop (𝓝 0)) (R : MetricFlowPair.{0} (Iic (0 : ℝ)))
    (ι : RowBridgeIdentification L R) {a b : ℝ} (hab : Icc a b ⊆ Iic (0 : ℝ)) {d : ℝ}
    (hd : 0 < d) :
    ∀ᶠ k in atTop, ∃ _ : Icc a b ⊆ Icc (L.bridgeRows Y σ t' x' ε hε hwin hent k).shiftStart 0,
      fDistanceOn (L.bridgeRows Y σ t' x' ε hε hwin hent k).slabPair R (Icc a b) ∅ ≤
        ENNReal.ofReal (4 * d) := by
  set a₀ : ℝ := min a (-1)
  have ha₀1 : a₀ ≤ -1 := min_le_right _ _
  have hη : 0 < d ^ 2 := pow_pos hd 2
  have hWlim : Icc a₀ (-d ^ 2) ⊆ limitTimes ⊤ := fun t ht => by
    rw [limitTimes_top]
    exact lt_of_le_of_lt ht.2 (neg_lt_zero.2 hη)
  obtain ⟨hnull, hev, hconv⟩ := L.converges a₀ (-d ^ 2) hWlim
  have hσt : Tendsto σ atTop atTop := hσ.tendsto_atTop
  have E1 := hσt.eventually hev
  have E2 := hσt.eventually (hconv.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hd)))
  have E3 := hσt.eventually (hclose a₀ (-d ^ 2) (neg_lt_zero.2 hη) d hd)
  have E4 := hεt.eventually (gt_mem_nhds (inv_pos.2 (show (0 : ℝ) < -a₀ by linarith)))
  filter_upwards [E1, E2, E3, E4] with k hk1 hk2 hk3 hk4
  have hεk : -(ε k)⁻¹ ≤ a₀ := by
    have : -a₀ < (ε k)⁻¹ := (lt_inv_comm₀ (by linarith) (hε k).1).2 hk4
    linarith
  have hstart := L.bridgeRows_shiftStart Y σ t' x' ε hε hwin hent k
  have hA : Icc a₀ 0 ⊆ Icc (L.bridgeRows Y σ t' x' ε hε hwin hent k).shiftStart 0 :=
    fun t ht => ⟨by rw [hstart]; linarith [ht.1], ht.2⟩
  have hsubA : Icc a b ⊆ Icc a₀ 0 := fun t ht => ⟨(min_le_left _ _).trans ht.1, hab ht⟩
  have hWA : Icc a₀ (-d ^ 2) ⊆ Icc a₀ 0 := Icc_subset_Icc le_rfl (by linarith)
  have hW1 := hWA.trans hA
  have hW2 : Icc a₀ (-d ^ 2) ⊆ Iic (0 : ℝ) := fun t ht => (hWA ht).2
  have hW3 : Icc a₀ (-d ^ 2) ⊆ limitTimes (L.toSmoothSeq.T (σ k)) := hk1.1
  refine ⟨hsubA.trans hA, ?_⟩
  -- the strip `(-η, 0]`
  have hvol : volume (Icc a₀ 0 \ Icc a₀ (-d ^ 2)) ≤ ENNReal.ofReal (d ^ 2) := by
    calc volume (Icc a₀ 0 \ Icc a₀ (-d ^ 2)) ≤ volume (Ioc (-d ^ 2) (0 : ℝ)) := by
          refine measure_mono fun t ht => ⟨?_, ht.1.2⟩
          by_contra hn
          exact ht.2 ⟨ht.1.1, not_lt.1 hn⟩
      _ = ENNReal.ofReal (d ^ 2) := by
          rw [Real.volume_Ioc]
          congr 1
          ring
  have hfin : volume (Icc a₀ 0 \ Icc a₀ (-d ^ 2)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
  have hsqrt : ENNReal.ofReal (Real.sqrt (volume (Icc a₀ 0 \ Icc a₀ (-d ^ 2))).toReal) ≤
      ENNReal.ofReal d := by
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.sqrt (volume (Icc a₀ 0 \ Icc a₀ (-d ^ 2))).toReal ≤ Real.sqrt (d ^ 2) :=
          Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal hη.le hvol)
      _ = d := Real.sqrt_sq hd.le
  -- the window `[a₀, -η]`
  have h1 : fDistance ((L.bridgeRows Y σ t' x' ε hε hwin hent k).slabPair.restrict hW1)
      ((L.toSmoothSeq.pair (σ k)).restrict hW3) ∅ ≤ ENNReal.ofReal d := by
    rw [fDistance_restrict_eq_fDistanceOn]
    exact hk3 Y (ε k) (hε k) (hwin k) (hent k) hεk
  have h2 : fDistance ((L.toSmoothSeq.pair (σ k)).restrict hW3) (L.limit.restrict hWlim) ∅ ≤
      ENNReal.ofReal d :=
    (fDistance_mono_retained _ _ (empty_subset (L.J ∩ Icc a₀ (-d ^ 2)))).trans
      ((fDistance_restrict_le_fDistanceWithin (pairFamily L.toSmoothSeq ⊤ L.limit) L.C (σ k)
        hW3 hWlim hnull).trans hk2.le)
  have h3 := fDistance_limit_restrict_eq_zero ι hWlim hW2
  have hmain : fDistanceOn (L.bridgeRows Y σ t' x' ε hε hwin hent k).slabPair R
      (Icc a₀ (-d ^ 2)) ∅ ≤ ENNReal.ofReal d + (ENNReal.ofReal d + 0) := by
    rw [← fDistance_restrict_eq_fDistanceOn hW1 hW2]
    refine (fDistance_triangle _ ((L.toSmoothSeq.pair (σ k)).restrict hW3) _ _).trans
      (add_le_add h1 ?_)
    refine (fDistance_triangle _ (L.limit.restrict hWlim) _ _).trans (add_le_add h2 h3.le)
  calc fDistanceOn (L.bridgeRows Y σ t' x' ε hε hwin hent k).slabPair R (Icc a b) ∅
      = fDistanceOn (L.bridgeRows Y σ t' x' ε hε hwin hent k).slabPair R (Icc a b)
          (∅ ∩ Icc a b) := by rw [empty_inter]
    _ ≤ fDistanceOn (L.bridgeRows Y σ t' x' ε hε hwin hent k).slabPair R (Icc a₀ 0) ∅ :=
        fDistanceOn_restrict_le hsubA measurableSet_Icc.nullMeasurableSet ∅
    _ ≤ fDistanceOn (L.bridgeRows Y σ t' x' ε hε hwin hent k).slabPair R
          (Icc a₀ (-d ^ 2)) ∅ +
          ENNReal.ofReal (Real.sqrt (volume (Icc a₀ 0 \ Icc a₀ (-d ^ 2))).toReal) :=
        fDistanceOn_le_add_sqrt hWA measurableSet_Icc.nullMeasurableSet hfin
    _ ≤ ENNReal.ofReal d + (ENNReal.ofReal d + 0) + ENNReal.ofReal d := add_le_add hmain hsqrt
    _ ≤ ENNReal.ofReal (4 * d) := by
        rw [add_zero, ← ENNReal.ofReal_add hd.le hd.le,
          ← ENNReal.ofReal_add (by positivity) hd.le]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The slab pairs of the bridge rows converge to `R` within one correspondence** (Bamler III,
l.7393; Bamler II, Theorem 6.6), for row points with shifted kernel closeness: there is a
complete separable correspondence in which they converge on compacts, with `φ = id`. -/
theorem rowBridgeShiftConvergence (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤)
    (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)) (hclose : L.ShiftedKernelClose t' x')
    (Y : ℝ) (σ : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
    (hwin : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
      limitTimes (L.toSmoothSeq.T (σ k)))
    (hent : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
      (t' (σ k)) (x' (σ k)).val)
    (hσ : StrictMono σ) (hεt : Tendsto ε atTop (𝓝 0)) (R : MetricFlowPair.{0} (Iic (0 : ℝ)))
    (ι : RowBridgeIdentification L R) :
    ∃ C : MetricFlow.Correspondence.{0, 0}
        (fun o => (limitRowFamily (L.bridgeRows Y σ t' x' ε hε hwin hent) id R o).flow)
        (Iic (0 : ℝ)),
      (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧
        ConvergesWithinOnCompacts (limitRowFamily (L.bridgeRows Y σ t' x' ε hε hwin hent) id R)
          C ∅ := by
  obtain ⟨D, hc, hs, -, hD⟩ := exists_convergesWithinOnCompacts
    (limitRowFamily (L.bridgeRows Y σ t' x' ε hε hwin hent) id R)
    (show (Iic (0 : ℝ)).OrdConnected from ordConnected_Iic) ∅ fun a b hab δ hδ => by
      obtain ⟨r, -, hr0, hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
      have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
      filter_upwards [L.eventually_fDistanceOn_bridgeRows_le t' x' hclose Y σ ε hε hwin hent hσ
        hεt R ι hab (show 0 < r / 4 by positivity)] with k hk
      obtain ⟨h, hk⟩ := hk
      rw [show 4 * (r / 4) = r by ring] at hk
      have he := fDistance_restrict_eq_fDistanceOn
        (P := limitRowFamily (L.bridgeRows Y σ t' x' ε hε hwin hent) id R (some k))
        (Q := limitRowFamily (L.bridgeRows Y σ t' x' ε hε hwin hent) id R none) h hab
        (∅ ∩ Icc a b)
      refine ⟨h, he.trans_lt ?_⟩
      rw [empty_inter]
      exact lt_of_le_of_lt hk hrδ
  exact ⟨D, hc, hs, hD⟩

end NoncollapsedRFLimit

/-! ## The assembly -/

/-- **The sibling `RowBridgeTimeShiftLimitStatement` along the row points of Lemma 19.1**, over
the one-row Lemma 19.1 child and the shared variance child. The row points come from
`exists_shiftedKernelClose`; `R` is the extension `𝒳_0 = {x_max}` of `L.limit`
(`exists_rowBridgeLimitExtension`, with `singletonExtensionFutureContinuous`), whose bounds of
Definition 7.1 are `compactnessBounds_of_singleton_zero`; the convergence is
`rowBridgeShiftConvergence`, with `φ = id`. -/
theorem rowBridgeTimeShiftLimit_of_shiftRoute (h19 : RowBridgeShiftKernelStatement)
    (hvar : RowBridgeLimitVarianceStatement n) : RowBridgeTimeShiftLimitStatement n := by
  intro Y₀ τ₀ L
  obtain ⟨t', x', hfin, hclose⟩ := L.exists_shiftedKernelClose h19
  refine ⟨t', x', hfin, fun Y σ ε hε hwin hent hσ hεt => ?_⟩
  obtain ⟨R, hR, hfcR, hH, hs, ⟨ι⟩⟩ :=
    L.exists_rowBridgeLimitExtension (hvar Y₀ τ₀ L t' x' hfin) singletonExtensionFutureContinuous
  obtain ⟨C, hc, hsep, hC⟩ :=
    L.rowBridgeShiftConvergence t' x' hclose Y σ ε hε hwin hent hσ hεt R ι
  refine ⟨id, R, C, ⟨strictMono_id, hR, hfcR, fun J hJ => ?_, hs, hc, hsep, hC⟩, ⟨ι⟩⟩
  rw [finrank_euclideanSpace_fin]
  exact compactnessBounds_of_singleton_zero R hR hH hs J hJ

/-- **The row bridge along the row points of Lemma 19.1**, over the one-row Lemma 19.1 child
and the shared variance child (with child (e) `rowBridgeEntropy_of_rows`). -/
theorem noncollapsedRFLimitRowBridge_of_shiftRoute (h19 : RowBridgeShiftKernelStatement)
    (hvar : RowBridgeLimitVarianceStatement n) : NoncollapsedRFLimitRowBridgeStatement n :=
  noncollapsedRFLimitRowBridge_of_timeShiftLimit (rowBridgeTimeShiftLimit_of_shiftRoute h19 hvar)

end RicciFlow.Bamler.Structure
