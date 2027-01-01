/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationChartChildren
import RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated
import RicciFlow.Bamler.Spacetime.SliceTransition
import RicciFlow.Analysis.Heat.InitialRegularityDischarge

/-! # Child 7b-1(β), the flow-out chart, proved; 7b over child (α)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7140–7144; Bamler II Theorem 9.12
(the flow-box chart). `flowOutTranslationChart` proves `FlowOutTranslationChartStatement`:
the flow-box chart `RegularChart.flowBox` over the slice-manifold open set `S` with times
`(-3/4, -1/2)`, charts compatible by the `H`-concentration (Claim 9.12.1 via
`transitionsTimeIndependent_of_isHConcentrated` and the proved `localInitialRegularity`),
survival from the charts of (α) (`survivesTo_chart_of_mem_times`), base-time identity
`toSpaceTime_flowBox_self` and base-time metric `flowBoxMetric_self`.

Consequences, over child (α) alone:

* `centredLimitFlatTranslationChart_of_translations`: child 7b-1;
* `centredLimitFlatProductComponent_of_translations`: child 7b;
* `centredLimitFlatComponent_of_fiber_translations`: the parent
  `CentredLimitFlatComponentStatement`, over 7a and (α).

## Prop 16.1

The frozen statements of 7b, 7b-1 and the parent take Prop 16.1 as the premise
`EpsRegCodimTwoDomainStatement E` of their `∀`. This file does not use it; the corollaries that
supply it with the proved `epsRegCodimTwoDomain` are kept apart, in
`CentredLimitFlatProductComponentP161.lean`, because that theorem's closure contains
`CodimTwoLimitRegularFlatGen` and other constants flagged by the Lane C scan.
-/

set_option autoImplicit false
noncomputable section
open Set Filter TopologicalSpace
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `-5/8` lies in the window `(-3/4, -1/2)`. -/
theorem neg_five_eighths_mem_window : (-5 / 8 : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) :=
  ⟨by norm_num, by norm_num⟩

/-- **Child 7b-1(β), proved: the flow-out chart.** -/
theorem flowOutTranslationChart : FlowOutTranslationChartStatement.{u} := by
  intro I F H hF hI hIn hJI S s₀ yb Φ hS hΦ h0 hback hmove hlip hyfib
  have hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity hF)
  have hJ : ∀ r ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), Ioo (-3 / 4 : ℝ) (-1 / 2) ∈ 𝓝[I] r :=
    fun r hr => mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hr.1 hr.2)
  have hsurv : ∀ x ∈ S, Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆
      (F.regularPartSpacetime hI hIn hcompat).survivalTimes (x : F.regularPart) := by
    intro x hx r hr
    obtain ⟨c', b, h₁, hc'J, hb⟩ := hS x hx
    have hopen : ∀ s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), s ∈ c'.openTimes := fun s hs =>
      ⟨hc'J hs, mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) hc'J)⟩
    have hφ : c'.toRegularPartChart ∈ (F.regularPartSpacetime hI hIn hcompat).atlas := ⟨c', rfl⟩
    have h := RicciFlow.Geometry.RicciFlowSpacetime.survivesTo_chart_of_mem_times
      (𝓢 := F.regularPartSpacetime hI hIn hcompat) (φ := c'.toRegularPartChart) hφ b
      (hopen _ neg_five_eighths_mem_window) (hopen r hr)
    have hx' : c'.toRegularPartChart (b, ⟨-5 / 8, hopen _ neg_five_eighths_mem_window⟩) =
        (x : F.regularPart) := Subtype.ext hb
    rw [hx'] at h
    exact h.mem_survivalTimes
  have hmet := SliceManifold.flowBoxMetric_self hI hIn hcompat S
  refine ⟨RegularChart.flowBox hI hIn hcompat S ordConnected_Ioo hJI hJ hsurv, s₀,
    neg_five_eighths_mem_window, yb, Φ, rfl, subset_rfl,
    RegularChart.toSpaceTime_flowBox_self hI hIn hcompat S ordConnected_Ioo hJI hJ hsurv
      neg_five_eighths_mem_window s₀, hΦ, h0, hback, ?_, ?_, ?_⟩
  · rw [← hmet] at hmove
    exact hmove
  · rw [← hmet] at hlip
    exact hlip
  · rw [← hmet] at hyfib
    exact hyfib

/-- **Child 7b-1 over child (α) alone**, (β) discharged. -/
theorem centredLimitFlatTranslationChart_of_translations
    (hα : CentredLimitFlatTranslationSliceStatement.{u} E) :
    CentredLimitFlatTranslationChartStatement.{u} E :=
  centredLimitFlatTranslationChart_of_children hα flowOutTranslationChart

/-- **Child 7b over child (α) alone.** -/
theorem centredLimitFlatProductComponent_of_translations
    (hα : CentredLimitFlatTranslationSliceStatement.{u} E) :
    CentredLimitFlatProductComponentStatement.{u} E :=
  centredLimitFlatProductComponent_of_children_closed
    (centredLimitFlatTranslationChart_of_translations hα)

/-- **The flat component (`CentredLimitFlatComponentStatement`) over 7a and (α).** -/
theorem centredLimitFlatComponent_of_fiber_translations
    (hfib : CentredLimitFiberSurvivalStatement.{u} E)
    (hα : CentredLimitFlatTranslationSliceStatement.{u} E) :
    CentredLimitFlatComponentStatement.{u} E :=
  centredLimitFlatComponent_of_children hfib (centredLimitFlatProductComponent_of_translations hα)

end RicciFlow.Bamler.Structure
