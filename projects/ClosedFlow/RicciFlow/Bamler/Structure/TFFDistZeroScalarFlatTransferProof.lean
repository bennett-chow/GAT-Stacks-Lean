/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.TFScalarZeroSplit
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction
import RicciFlow.Bamler.MetricFlow.PairIntrinsicSeparation
import RicciFlow.Bamler.MetricFlow.PairTimewiseUniqueness
import RicciFlow.Bamler.MetricFlow.FutureContinuityRestrict
import RicciFlow.MeasureTheory.Measure.ConullRightLimitClosure

/-! # (C1) of the tangent-flow scalar-zero step: `𝔽`-distance `0` transfers `R ≡ 0`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the claim in the proof of Theorem 2.16
(l.7537–7563) and the end of the proof of Theorem 2.18 (l.7654–7661); child (C1) of
`TFScalarZeroSplit.lean`.

The transfer is short once a flow isometry over an open time window is available, because the
Lean regular charts are transported by flow isometries with the SAME chart manifold, metric and
times (`RegularChart.mapFlowIsometry`; Bamler II, Definition `Def_regular_pt`, l.4951: the
conditions are intrinsic to the flow, so the chart metric `g` is unchanged and so is `R_g`).

* `TFWindowFlowIsometryStatement` (child (a)): on every open window `(a, b)`, `a < b < 0`, the
  flows of `Q|_{t<0}` and of `L'` are flow isometric. Proved (`tfWindowFlowIsometry`) from the
  Lean forms of Bamler II `Thm_IF_metric_space` (`isAEIsometricOn_of_fDistance_eq_zero`) and
  `Thm_extend_isometry` (`exists_aeIsometry_of_flowIsometry_of_rightDense`).
* `tfFDistZeroScalarFlatTransfer_of_window`: (C1) over child (a). A chart of the regular part
  of `Q|_{t<0}` is `c.toRegularPartChart` for a regular chart `c`
  (`IsHConcentrated.regularPartSpacetime_atlas`). At a chart point of time `s`, restrict `c` to
  the window `(s - 1, s / 2)` (`RegularChart.restrictFlowTime`), carry it to `L'` by the window
  isometry (`RegularChart.mapFlowIsometry`) and lift it to a regular chart of `L'.flow`
  (`RegularChart.liftTimeRestrictionOfLeftAccumulation`). The result has the metric of `c`, and
  `s` is a relatively interior time of it, so `R ≡ 0` on `ℛ(L')` gives `R_{g(s)} = 0`.
* `tfFDistZeroScalarFlatTransfer`: (C1) with no children.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- **Child (a): window flow isometries.** Under the hypotheses of
`TFFDistZeroScalarFlatTransferStatement`, for every window `(a, b)` with `a < b < 0` the flow of
`Q|_{t<0}` restricted to `(a, b)` is flow isometric to the flow of `L'` restricted to `(a, b)`.
*Source:* Bamler II (`synthflow31-arxiv-2.tex`), Theorem `Thm_IF_metric_space` (l.3006):
`d_𝔽 = 0` on `[a, b]` gives an almost always isometry of the pairs over `[a, b]`; Theorem
`Thm_extend_isometry` (l.2470) extends it to every time at which both flows are future
continuous with `supp μ_t = 𝒳_t`.
*Why true:* in Lean, `MetricFlowPair.isAEIsometricOn_of_fDistance_eq_zero`
(`PairIntrinsicSeparation.lean`) gives the almost always isometry on `[a, b]`, and
`MetricFlowPair.exists_aeIsometry_of_flowIsometry_of_rightDense` (`PairTimewiseUniqueness.lean`,
journal Theorem 4.17) extends it to every time of `[a, b)`: both pairs have full support (a
structure field), `L'` is future continuous and `H_n`-concentrated (fields of
`NoncollapsedRFLimit`), and so is `Q` (hypotheses); the conull good set is right dense in
`[a, b)`. Restricting to `(a, b)` gives the flow isometry. -/
def TFWindowFlowIsometryStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀' τ₀' : ℝ} (L' : NoncollapsedRFLimit n Y₀' τ₀' ⊤)
    (Q : MetricFlowPair.{0} (Iic (0 : ℝ))),
    Q.IsFullyDefinedOn (Iic 0) → Q.flow.IsFutureContinuous →
    Q.flow.IsHConcentrated (bamlerHn n) →
    (∀ a b : ℝ, a < b → ∀ hb : b < 0,
      MetricFlowPair.fDistance
        (L'.limit.restrict (Icc_subset_limitTimes_top (a := a) hb))
        (Q.restrict (Icc_subset_Iic_zero (a := a) hb)) ∅ = 0) →
    ∀ (a b : ℝ), a < b → b < 0 →
    ∀ (hQ : Ioo a b ⊆ (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times)
      (hL : Ioo a b ⊆ L'.limit.times),
      Nonempty (FlowIsometry
        ((Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow.restrict hQ)
        (L'.flow.restrict hL))

/-- **Child (a), proved.** `d_𝔽 = 0` on `[a, b]` gives an almost always isometry of the pairs
(`isAEIsometricOn_of_fDistance_eq_zero`); its good times are conull, hence right dense in
`(a, b)`, and Theorem 4.17 (`exists_aeIsometry_of_flowIsometry_of_rightDense`, both flows
`H_n`-concentrated and future continuous) extends it to every time of `(a, b)`. -/
theorem tfWindowFlowIsometry : TFWindowFlowIsometryStatement := by
  intro n _ Y₀' τ₀' L' Q hfd hfc hconcQ hdist a b hab hb hQ hL
  obtain ⟨φ, -⟩ := isAEIsometricOn_of_fDistance_eq_zero _ _ (hdist a b hab hb)
  let P₁ := L'.limit.restrict (Icc_subset_limitTimes_top (a := a) hb)
  let P₂ := Q.restrict (Icc_subset_Iic_zero (a := a) hb)
  have hLP : Ioo a b ⊆ P₁.times := fun t ht => ⟨Ioo_subset_Icc_self ht, hL ht⟩
  have hLQ : Ioo a b ⊆ P₂.times := fun t ht => ⟨Ioo_subset_Icc_self ht, (hQ ht).2⟩
  have hends : volume (Icc a b \ Ioo a b) = 0 := by
    rw [Icc_sdiff_Ioo_same hab.le]
    exact (Set.toFinite _).measure_zero _
  have hnP : volume (P₁.times \ Ioo a b) = 0 := measure_mono_null
    (show P₁.times \ Ioo a b ⊆ Icc a b \ Ioo a b from fun t ht => ⟨ht.1.1, ht.2⟩) hends
  have hnQ : volume (P₂.times \ Ioo a b) = 0 := measure_mono_null
    (show P₂.times \ Ioo a b ⊆ Icc a b \ Ioo a b from fun t ht => ⟨ht.1.1, ht.2⟩) hends
  let S : Set ℝ := φ.times ∩ Ioo a b
  have hSL : S ⊆ Ioo a b := inter_subset_right
  have hnS : volume (Ioo a b \ S) = 0 := measure_mono_null
    (show Ioo a b \ S ⊆ P₁.times \ φ.times from fun t ht => ⟨hLP ht.1, fun h => ht.2 ⟨h, ht.1⟩⟩)
    φ.null_left
  have hLR : Ioo a b ⊆ rightLimitClosure S := fun t ht =>
    ordConnected_Ioo.mem_rightLimitClosure_of_conull hnS ht
      (show (t + b) / 2 ∈ Ioo a b from ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩)
      (by linarith [ht.2])
  have hiP : Icc a b ∩ L'.limit.times ⊆ L'.limit.times := inter_subset_right
  have hiQ : Icc a b ∩ Q.times ⊆ Q.times := inter_subset_right
  have hcP : P₁.flow.IsHConcentrated (bamlerHn n) :=
    IsHConcentrated.restrict L'.flow L'.hConcentrated hiP
  have hcQ : P₂.flow.IsHConcentrated (bamlerHn n) := IsHConcentrated.restrict Q.flow hconcQ hiQ
  obtain ⟨ψ, hψ⟩ := exists_aeIsometry_of_flowIsometry_of_rightDense P₁ P₂ hcP hcQ hSL hLP hLQ
    hLR hnP hnQ
    (fun t ht _ => IsFutureContinuousAt.restrict L'.flow hiP ⟨t, hLP ht⟩
      (L'.futureContinuous ⟨t, (hLP ht).2⟩))
    (fun t ht _ => IsFutureContinuousAt.restrict Q.flow hiQ ⟨t, hLQ ht⟩ (hfc ⟨t, (hLQ ht).2⟩))
    (φ.iso.restrict (inter_subset_left : S ⊆ φ.times))
    (fun t => φ.map_probability ⟨t, t.2.1⟩)
  exact ⟨(ψ.iso.restrict hψ).symm⟩

/-- Every time of an open interval is a left-accumulation time of it. -/
private theorem isLeftAccumulationTime_Ioo {a b : ℝ} (t : Ioo a b) :
    IsLeftAccumulationTime (Ioo a b) t := by
  intro ε hε
  have h1 := t.2.1
  have h2 := t.2.2
  refine ⟨(t : ℝ) - min ε ((t : ℝ) - a) / 2, ⟨?_, ?_⟩, ?_, ?_⟩
  · have := min_le_right ε ((t : ℝ) - a)
    have := lt_min hε (sub_pos.mpr h1)
    linarith
  · have := lt_min hε (sub_pos.mpr h1)
    linarith
  · have := min_le_left ε ((t : ℝ) - a)
    have := lt_min hε (sub_pos.mpr h1)
    linarith
  · have := lt_min hε (sub_pos.mpr h1)
    linarith

/-- **(C1) over child (a).** `𝔽`-distance `0` on every window transfers `R ≡ 0` from the
regular part of `L'` to the regular part of `Q|_{t<0}`, chart by chart. -/
theorem tfFDistZeroScalarFlatTransfer_of_window (hW : TFWindowFlowIsometryStatement) :
    TFFDistZeroScalarFlatTransferStatement := by
  intro n _ Y₀' τ₀' L' Q hfd hfc hconcQ hdist hR hconc hI hIn φ hφa hφ p
  obtain ⟨c, rfl⟩ : ∃ c : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow.RegularChart,
      c.toRegularPartChart = φ := hφa
  have hsQ : (p.2 : ℝ) ∈ (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times :=
    c.times_subset p.2.2.1
  have hs0 : (p.2 : ℝ) < 0 := hsQ.1
  have hab : (p.2 : ℝ) - 1 < p.2 / 2 := by linarith
  have hb : (p.2 : ℝ) / 2 < 0 := by linarith
  have hsJ : (p.2 : ℝ) ∈ Ioo ((p.2 : ℝ) - 1) (p.2 / 2) := ⟨by linarith, by linarith⟩
  have hJQ : Ioo ((p.2 : ℝ) - 1) (p.2 / 2) ⊆
      (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times := fun t ht =>
    ⟨show t < 0 by linarith [ht.2], hfd (show t ≤ 0 by linarith [ht.2])⟩
  have hJL : Ioo ((p.2 : ℝ) - 1) (p.2 / 2) ⊆ L'.limit.times := by
    rw [L'.times_eq]
    exact fun t ht => ⟨show t < 0 by linarith [ht.2], ENNReal.ofReal_lt_top⟩
  obtain ⟨ι⟩ := hW L' Q hfd hfc hconcQ hdist _ _ hab hb hJQ hJL
  let c₁ := c.restrictFlowTime hJQ ordConnected_Ioo
    (isOpen_Ioo.preimage continuous_subtype_val) isLeftAccumulationTime_Ioo
  let c₃ : L'.flow.RegularChart := (c₁.mapFlowIsometry ι).liftTimeRestrictionOfLeftAccumulation
    (isOpen_Ioo.preimage continuous_subtype_val) isLeftAccumulationTime_Ioo
  have hQo : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times ∈ 𝓝 (p.2 : ℝ) :=
    mem_of_superset (Iio_mem_nhds hs0) fun t ht => ⟨ht, hfd (Iio_subset_Iic_self ht)⟩
  have hct : c.times ∈ 𝓝 (p.2 : ℝ) := by
    have h := p.2.2.2
    rwa [nhdsWithin_eq_nhds.mpr hQo] at h
  have hmem : (p.2 : ℝ) ∈ c₃.openTimes :=
    ⟨⟨p.2.2.1, hsJ⟩, mem_nhdsWithin_of_mem_nhds (inter_mem hct (isOpen_Ioo.mem_nhds hsJ))⟩
  exact hR c₃.toRegularPartChart ⟨c₃, rfl⟩ hφ (p.1, ⟨p.2, hmem⟩)

/-- **(C1) `TFFDistZeroScalarFlatTransferStatement`, proved.** -/
theorem tfFDistZeroScalarFlatTransfer : TFFDistZeroScalarFlatTransferStatement :=
  tfFDistZeroScalarFlatTransfer_of_window tfWindowFlowIsometry

end RicciFlow.Bamler.Structure
