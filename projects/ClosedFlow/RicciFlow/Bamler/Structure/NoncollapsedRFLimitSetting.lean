/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimit
import RicciFlow.Bamler.MetricFlow.RicciFlowConcentration
import RicciFlow.Bamler.MetricFlow.SuperRicciFlowCompactnessClass
import RicciFlow.Bamler.Structure.Box210

/-! # The noncollapsed `𝔽`-limit setting satisfies the standing assumptions of Bamler II, §9.4

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Subsection 2.3 (l.640–681), against the
standing assumptions `Setting` of Bamler II, Section 9.4 (journal version), which Lane B's
frozen statements consume.

* Time sets: `limitTimes T` is left-open, has a later time above each of its times, and has no
  greatest element.
* The family `L.pairs = pairFamily L.toSmoothSeq Tinf L.limit`: its time domains, full
  definedness, interval and nontriviality facts, `H_n`-concentration, full support of the row
  conjugate heat flows, intrinsic rows, compatibility of the regular charts.
* `NoncollapsedRFLimit.toSetting`: `Setting L.pairs L.C W (bamlerHn n)` for every `W ⊆ L.J`
  (in particular `W = ∅`), and `toSetting'` with `bamlerHn (finrank ℝ (EuclideanSpace ℝ (Fin n)))`.
* `box210Setting`: Lane B's `Box210SettingStatement` (`Box210.lean`).
* `NoncollapsedRFLimit.nash_eq`: `L.nash` is literally `limitPointedNash` of `(L.pairs none).flow`.

No hypothesis is added: every field of `Setting` is proved from the setting. The rows are NOT
`NashSupportRow`s of Lane B in general (their conjugate heat flows are arbitrary, not kernels
based at a pole, and their time domains `(-T_i, 0)` have no greatest time).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped NNReal ENNReal
namespace RicciFlow.Bamler.Structure

/-! ## Time sets -/

/-- `(-T, 0)` has a later time above each of its times. -/
theorem limitTimes_exists_gt {T : ℝ≥0∞} {t : ℝ} (ht : t ∈ limitTimes T) :
    ∃ s ∈ limitTimes T, t < s := by
  refine ⟨t / 2, ⟨by linarith [ht.1], ?_⟩, by linarith [ht.1]⟩
  exact (ENNReal.ofReal_le_ofReal (by linarith [ht.1])).trans_lt ht.2

/-- `(-T, 0)` has no greatest time. -/
theorem limitTimes_not_isGreatest (T : ℝ≥0∞) (tm : ℝ) : ¬ IsGreatest (limitTimes T) tm := by
  intro h
  obtain ⟨s, hs, hlt⟩ := limitTimes_exists_gt h.1
  exact absurd (h.2 hs) (not_le.2 hlt)

/-- `(-T, 0)` is left-open. -/
theorem limitTimes_leftOpen (T : ℝ≥0∞) : ∀ t ∈ limitTimes T, ∃ s ∈ limitTimes T, s < t := by
  intro t ht
  obtain ⟨r, hr0, htr, hrT⟩ := ENNReal.lt_iff_exists_real_btwn.mp ht.2
  have htr' : -t < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith [ht.1])).1 htr
  refine ⟨-((-t + r) / 2), ⟨by linarith [ht.1], ?_⟩, by linarith⟩
  rw [neg_neg]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hrT

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-! ## The family -/

/-- The family `(𝒳^i)_{i ∈ ℕ} ∪ {𝒳^*}` of the setting. -/
abbrev pairs : ∀ o : Option ℕ, MetricFlowPair.{0}
    (o.elim (limitTimes Tinf) fun i => limitTimes (L.toSmoothSeq.T i)) :=
  pairFamily L.toSmoothSeq Tinf L.limit

/-- The ambient time domains of the family are `(-T_∞, 0)` and `(-T_i, 0)`. -/
theorem pairs_index_eq (o : Option ℕ) :
    (o.elim (limitTimes Tinf) fun i => limitTimes (L.toSmoothSeq.T i)) =
      limitTimes (o.elim Tinf L.toSmoothSeq.T) := by
  cases o <;> rfl

/-- The ambient time domains are intervals. -/
theorem pairs_index_ordConnected (o : Option ℕ) :
    (o.elim (limitTimes Tinf) fun i => limitTimes (L.toSmoothSeq.T i)).OrdConnected := by
  rw [L.pairs_index_eq o]
  exact limitTimes_ordConnected _

/-- The ambient time domains are left-open. -/
theorem pairs_index_leftOpen (o : Option ℕ) :
    ∀ t ∈ (o.elim (limitTimes Tinf) fun i => limitTimes (L.toSmoothSeq.T i)),
      ∃ s ∈ (o.elim (limitTimes Tinf) fun i => limitTimes (L.toSmoothSeq.T i)), s < t := by
  rw [L.pairs_index_eq o]
  exact limitTimes_leftOpen _

/-- The pairs are defined at every ambient time. -/
theorem pairs_fullyDefined (o : Option ℕ) :
    (L.pairs o).IsFullyDefinedOn
      (o.elim (limitTimes Tinf) fun i => limitTimes (L.toSmoothSeq.T i)) := by
  cases o with
  | none => exact L.fullyDefined
  | some i => exact isFullyDefinedOn_ofConjugateHeatFlowSupport _ subset_rfl

/-- The actual time domains of the pairs are the ambient ones. -/
theorem pairs_times (o : Option ℕ) :
    (L.pairs o).times = (o.elim (limitTimes Tinf) fun i => limitTimes (L.toSmoothSeq.T i)) :=
  (L.pairs o).subset.antisymm (L.pairs_fullyDefined o)

/-- The actual time domains of the pairs are intervals. -/
theorem pairs_ordConnected (o : Option ℕ) : (L.pairs o).times.OrdConnected := by
  rw [L.pairs_times o]
  exact L.pairs_index_ordConnected o

/-- The actual time domains of the pairs are nontrivial. -/
theorem pairs_nontrivial (o : Option ℕ) : (L.pairs o).times.Nontrivial :=
  L.pairFamily_nontrivial o

/-- Every pair has a later time above each of its times. -/
theorem pairs_exists_gt (o : Option ℕ) {t : ℝ} (ht : t ∈ (L.pairs o).times) :
    ∃ s ∈ (L.pairs o).times, t < s := by
  rw [L.pairs_times o, L.pairs_index_eq o] at ht ⊢
  exact limitTimes_exists_gt ht

/-- **The row conjugate heat flows have full support** at every time: each time of `(-T_i, 0)`
has a later time, and the heat kernel of a compact connected Ricci flow is positive. -/
theorem row_support_eq_univ (i : ℕ) (t : limitTimes (L.toSmoothSeq.T i)) :
    ((L.toSmoothSeq.μ i).probability t : Measure ((L.toSmoothSeq.rowFlow i).Slice t)).support =
      univ := by
  obtain ⟨s, hs, hlt⟩ := limitTimes_exists_gt t.2
  rw [ConjugateHeatFlow.support_eq_sliceSupport _ (L.toSmoothSeq.μ i) t ⟨s, hs⟩ hlt]
  exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ _ _ _ _
    (show t < (⟨s, hs⟩ : limitTimes (L.toSmoothSeq.T i)) from hlt)

/-- **The row flows are intrinsic** (Bamler II, Definition 8.1): their slices are the full
Riemannian slices, which are length spaces. -/
theorem row_isIntrinsic (i : ℕ) : (L.pairs (some i)).flow.IsIntrinsic := by
  intro t
  let t' : limitTimes (L.toSmoothSeq.T i) := t
  have hlen : IsLengthSpace ((L.toSmoothSeq.rowFlow i).Slice t') :=
    isIntrinsic_metricFlowOfRicciFlowOn _ _ _ t'
  let e : (MetricFlowPair.ofConjugateHeatFlowSupport (L.toSmoothSeq.μ i)).flow.Slice t' ≃ᵢ
      (L.toSmoothSeq.rowFlow i).Slice t' :=
    ofConjugateHeatFlowSupportSliceIsometry (L.toSmoothSeq.μ i) t' (L.row_support_eq_univ i t')
  exact IsLengthSpace.of_isometryEquiv e.symm hlen

/-- **All flows of the family are `H_n`-concentrated.** -/
theorem pairs_isHConcentrated (o : Option ℕ) : (L.pairs o).flow.IsHConcentrated (bamlerHn n) := by
  cases o with
  | none => exact L.hConcentrated
  | some i =>
    have h := IsHConcentrated.restrictSupport (L.toSmoothSeq.μ i)
      (isHConcentrated_metricFlowOfRicciFlowOn (limitTimes_ordConnected (L.toSmoothSeq.T i))
        (L.toSmoothSeq.isRicciFlowOn i) (L.toSmoothSeq.isKernel i))
    rw [finrank_euclideanSpace_fin] at h
    exact h

/-! ## The standing assumptions -/

/-- **The noncollapsed `𝔽`-limit satisfies the standing assumptions of Bamler II, Section 9.4**,
for every time-wise set `W ⊆ L.J` (in particular `W = ∅`). The terminal clause is vacuous: the
limit times `(-T_∞, 0)` have no greatest element. -/
theorem toSetting {W : Set ℝ} (hW : W ⊆ L.J) : Setting L.pairs L.C W (bamlerHn n) where
  ordConnected := L.pairs_index_ordConnected
  fullyDefined := L.pairs_fullyDefined
  almostAlwaysIntrinsic i := (L.row_isIntrinsic i).isAlmostAlwaysIntrinsic
  hConcentrated := L.pairs_isHConcentrated
  leftOpen := L.pairs_index_leftOpen
  ambient := rfl
  converges := L.converges.mono hW
  terminal tm htm := absurd htm (limitTimes_not_isGreatest Tinf tm)

/-- `toSetting` with the constant written as `bamlerHn (finrank ℝ E)`, `E = ℝⁿ` (the form of
Lane B's binders). -/
theorem toSetting' {W : Set ℝ} (hW : W ⊆ L.J) :
    Setting L.pairs L.C W (bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) := by
  simpa using L.toSetting hW

/-- **The regular charts of the family are compatible** (from the setting). -/
theorem pairs_regularPartsCompatible : RegularPartsCompatible L.pairs :=
  (L.toSetting (empty_subset _)).regularPartsCompatible'

end NoncollapsedRFLimit

/-- **Lane B's adapter `Box210SettingStatement`** (`Box210.lean`), proved: the case `W = ∅` of
`NoncollapsedRFLimit.toSetting`. -/
theorem box210Setting : Box210SettingStatement := fun L => L.toSetting (empty_subset _)

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-! ## The pointed Nash entropy -/

/-- **`L.nash` is the D02 pointed Nash entropy of the limit flow of the family**, literally. -/
theorem nash_eq (t : L.limit.times) (x : L.flow.Slice t) (τ : ℝ) :
    L.nash t x τ = limitPointedNash (L.pairs none).flow n ⟨t, x⟩ τ :=
  rfl

/-- `nash_eq` with the dimension written as `finrank ℝ (EuclideanSpace ℝ (Fin n))`. -/
theorem nash_eq' (t : L.limit.times) (x : L.flow.Slice t) (τ : ℝ) :
    L.nash t x τ = limitPointedNash (L.pairs none).flow
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) ⟨t, x⟩ τ := by
  rw [finrank_euclideanSpace_fin]
  rfl

end NoncollapsedRFLimit

end RicciFlow.Bamler.Structure
