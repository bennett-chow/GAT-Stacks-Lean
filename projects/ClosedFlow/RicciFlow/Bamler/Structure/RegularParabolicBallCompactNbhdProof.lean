/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarPathLiftingCoreSplit
import RicciFlow.Bamler.Spacetime.FlowBox

/-! # (K): a compact neighbourhood of `P(z; s₁)` inside `P(z; s')`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a), l.4796
("`cl P(z; s₁) ⊂ P(z; s₂)` compact"). The child (K) `RegularParabolicBallCompactNbhdStatement` of
`regularStarPathLiftingCore_of_children` (`RegularStarPathLiftingCoreSplit.lean`).

For an abstract Ricci flow spacetime `𝓢` and an unscathed `P(x; s')` whose window lies in `I`,
with `0 < s₁ < s₂ < s'`:

* `L` = the worldlines of `cl B(x, s₁)` (closure in the slice `𝓜_t`, compact and inside
  `B(x, s')`) over `[t - s₁², t + s₁²]`, compact as the image of a compact set under the jointly
  continuous flow map (`continuousOn_survivalPoint_prod`);
* `O` = the worldlines of `B(x, s₂)` over `(t - s₂², t + s₂²)`, open: near each of its points
  the flow is `(c, r) ↦ φ(θ c, r)` with `θ` an injective local diffeomorphism
  (`exists_flowBoxRep_chart`), so a product box of the chart `φ` lies in `O`.

Main results:
* `RicciFlow.Geometry.RicciFlowSpacetime.isOpen_flowedSliceBall_Ioo`: `O` is open;
* `RicciFlow.Geometry.RicciFlowSpacetime.exists_isCompact_isOpen_parabolicBall`: (K) for an
  abstract spacetime;
* `regularParabolicBallCompactNbhd`: (K) proved;
* `regularStarPathLiftingCore_of_starBoxLifting`,
  `nashRowLimitCurvatureRadiusFloor'_of_starBoxLifting`: (PL) and B1-iii over (B) alone.

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), `Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology Manifold

universe u uE

namespace RicciFlow.Geometry.RicciFlowSpacetime

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] {𝓢 : RicciFlowSpacetime I 𝓜}

variable (𝓢) in
/-- **The flowed slice ball over an open time window is open**: the set of points `y(r)` with
`y ∈ B(x, A)` and `r ∈ (a, b)` is open in `𝓜`. Near `y₀(r₀)` the flow from a chart `φ₀` through
`y₀` to a chart `φ` through `y₀(r₀)` is `(c, r) ↦ φ(θ c, r)` with `θ` a local diffeomorphism
(`exists_flowBoxRep_chart`), so `φ(θ(V') × T)` is a neighbourhood inside the set. -/
theorem isOpen_flowedSliceBall_Ioo (x : 𝓜) (A a b : ℝ) :
    IsOpen {w : 𝓜 | ∃ y ∈ 𝓢.sliceBall x A, ∃ r ∈ Ioo a b, 𝓢.SurvivesTo y r w} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro w₀ ⟨y₀, hy₀, r₀, hr₀, hw₀⟩
  obtain ⟨φ₀, hφ₀, ⟨c₀, ⟨s, hs⟩⟩, hc₀⟩ := 𝓢.exists_mem_range y₀
  obtain rfl : s = 𝓢.time x := (φ₀.time_eq_of_apply_eq hc₀).symm.trans hy₀.1
  subst hc₀
  have hty : 𝓢.time (φ₀ (c₀, ⟨𝓢.time x, hs⟩)) = 𝓢.time x := time_chart_apply _ _ _
  have hsurv : uIcc (𝓢.time x) r₀ ⊆ 𝓢.survivalTimes (φ₀ (c₀, ⟨𝓢.time x, hs⟩)) :=
    fun r hr => mem_survivalTimes_of_mem_uIcc hw₀.mem_survivalTimes (by rw [hty]; exact hr)
  obtain ⟨φ, hφ, ⟨b₀, ⟨r', hr'⟩⟩, hb₀⟩ := 𝓢.exists_mem_range w₀
  obtain rfl : r' = r₀ := (φ.time_eq_of_apply_eq hb₀).symm.trans hw₀.time_eq
  have hmem : 𝓢.survivalPoint (φ₀ (c₀, ⟨𝓢.time x, hs⟩)) r' ∈ range φ := by
    rw [hw₀.survivalPoint_eq]
    exact ⟨_, hb₀⟩
  obtain ⟨V, hV, hc₀V, θ, hθ, -, hrep⟩ := exists_flowBoxRep_chart hφ₀ hs c₀ ordConnected_uIcc
    left_mem_uIcc hsurv right_mem_uIcc hφ hmem
  set V' : Set φ₀.Carrier := V ∩ 𝓢.chartSliceMap hs ⁻¹'
    (((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x A) with hV'
  have hV'o : IsOpen V' :=
    hV.inter ((𝓢.isOpen_sliceBall x A).preimage (𝓢.isOpenEmbedding_chartSliceMap hs).continuous)
  have hc₀V' : c₀ ∈ V' := ⟨hc₀V, hy₀⟩
  have hθV' : θ '' V' ∈ 𝓝 (θ c₀) := by
    rw [← hθ.isLocalHomeomorphOn.map_nhds_eq hc₀V]
    exact image_mem_map (hV'o.mem_nhds hc₀V')
  set T : Set φ.times := {q | (q : ℝ) ∈ Ioo a b} with hT
  have hTo : T ∈ 𝓝 (⟨r', hr'⟩ : φ.times) :=
    (isOpen_Ioo.preimage continuous_subtype_val).mem_nhds hr₀
  have hw₀φ : w₀ = φ (θ c₀, ⟨r', hr'⟩) := by
    rw [← hw₀.survivalPoint_eq]
    exact (hrep c₀ hc₀V r' hr').2
  have hG : φ '' ((θ '' V') ×ˢ T) ∈ 𝓝 w₀ := by
    rw [hw₀φ, ← φ.isOpenEmbedding.map_nhds_eq]
    exact image_mem_map (prod_mem_nhds hθV' hTo)
  refine mem_of_superset hG ?_
  rintro _ ⟨⟨_, q⟩, ⟨⟨c, hcV', rfl⟩, hq⟩, rfl⟩
  obtain ⟨h1, h2⟩ := hrep c hcV'.1 q q.2
  refine ⟨φ₀ (c, ⟨𝓢.time x, hs⟩), hcV'.2, q, hq, ?_⟩
  rw [← h2]
  exact survivesTo_survivalPoint h1

/-- **(K) for an abstract Ricci flow spacetime**: if `P(x; s')` is unscathed and its window
`[t - s'², t + s'²]` lies in `I`, then for `0 < s₁ < s'` there are a compact `L` and an open `O`
with `P(x; s₁) ⊆ L ⊆ O ⊆ P(x; s')`. -/
theorem exists_isCompact_isOpen_parabolicBall {x : 𝓜} {s₁ s' : ℝ} (hs₁ : 0 < s₁)
    (hs₁s' : s₁ < s') (hU : 𝓢.IsUnscathed x s' (s' ^ 2) (s' ^ 2))
    (hwin : Icc (𝓢.time x - s' ^ 2) (𝓢.time x + s' ^ 2) ⊆ I) :
    ∃ L O : Set 𝓜, IsCompact L ∧ IsOpen O ∧ 𝓢.parabolicBall x s₁ ⊆ L ∧ L ⊆ O ∧
      O ⊆ 𝓢.parabolicBall x s' := by
  set s₂ := (s₁ + s') / 2 with hs₂
  have h12 : s₁ < s₂ := by linarith
  have h2' : s₂ < s' := by linarith
  have hsq1 : s₁ ^ 2 < s₂ ^ 2 := pow_lt_pow_left₀ h12 hs₁.le two_ne_zero
  have hsq2 : s₂ ^ 2 < s' ^ 2 := pow_lt_pow_left₀ h2' (by linarith) two_ne_zero
  set K := closure (((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x s₁) with hKdef
  obtain ⟨hKc, hKs'⟩ := hU.isCompact_closure_of_lt hs₁s'
  have hK₂ : K ⊆ ((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x s₂ :=
    closure_sliceBall_subset h12
  have hsurv : ∀ y ∈ 𝓢.sliceBall x s', Icc (𝓢.time x - s' ^ 2) (𝓢.time x + s' ^ 2) ⊆
      𝓢.survivalTimes y := fun y hy => (subset_inter subset_rfl hwin).trans (hU.2 y hy)
  have hwin₁ : Icc (𝓢.time x - s₁ ^ 2) (𝓢.time x + s₁ ^ 2) ⊆
      Icc (𝓢.time x - s' ^ 2) (𝓢.time x + s' ^ 2) :=
    Icc_subset_Icc (by linarith) (by linarith)
  set f : 𝓢.slice (𝓢.time x) × ℝ → 𝓜 := fun p => 𝓢.survivalPoint (p.1 : 𝓜) p.2 with hf
  have hfc : ContinuousOn f (K ×ˢ Icc (𝓢.time x - s₁ ^ 2) (𝓢.time x + s₁ ^ 2)) := by
    refine (𝓢.continuousOn_survivalPoint_prod (𝓢.time x)).comp
      (f := fun p : 𝓢.slice (𝓢.time x) × ℝ => ((p.1 : 𝓜), p.2)) (by fun_prop) ?_
    rintro ⟨y, r⟩ ⟨hy, hr⟩
    exact ⟨y.2, hsurv y (hKs' hy) (hwin₁ hr)⟩
  refine ⟨f '' (K ×ˢ Icc (𝓢.time x - s₁ ^ 2) (𝓢.time x + s₁ ^ 2)),
    {w | ∃ y ∈ 𝓢.sliceBall x s₂, ∃ r ∈ Ioo (𝓢.time x - s₂ ^ 2) (𝓢.time x + s₂ ^ 2),
      𝓢.SurvivesTo y r w}, (hKc.prod isCompact_Icc).image_of_continuousOn hfc,
    𝓢.isOpen_flowedSliceBall_Ioo x _ _ _, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨y, hy, r, hr, hyr⟩ := 𝓢.mem_parabolicNbhd.1 hw
    exact ⟨(⟨y, hy.1⟩, r), ⟨subset_closure (show (⟨y, hy.1⟩ : 𝓢.slice (𝓢.time x)) ∈
      ((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x s₁ from hy), hr⟩, hyr.survivalPoint_eq⟩
  · rintro _ ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
    exact ⟨y, hK₂ hy, r, ⟨by linarith [hr.1], by linarith [hr.2]⟩,
      survivesTo_survivalPoint (hsurv y (hKs' hy) (hwin₁ hr))⟩
  · rintro w ⟨y, hy, r, hr, hyr⟩
    exact 𝓢.mem_parabolicNbhd.2 ⟨y, 𝓢.sliceBall_mono x h2'.le hy, r,
      ⟨by linarith [hr.1], by linarith [hr.2]⟩, hyr⟩

end RicciFlow.Geometry.RicciFlowSpacetime

open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence

namespace RicciFlow.Bamler.Structure

/-- **(K) proved** (Bamler III `Cl_rrm_conv_pt` (a), l.4796):
`exists_isCompact_isOpen_parabolicBall` in the regular part `R^o`, carried to space-time by the
open inclusion `R^o ⊆ X^o` (`isOpen_regularPart`). -/
theorem regularParabolicBallCompactNbhd : RegularParabolicBallCompactNbhdStatement.{u} := by
  intro I P hI hIn hcompat o z s₁ s' hs₁ hs₁s' hun hwin
  obtain ⟨hz, hU⟩ := hun
  obtain ⟨L, O, hL, hO, hPL, hLO, hOP⟩ :=
    RicciFlowSpacetime.exists_isCompact_isOpen_parabolicBall hs₁ hs₁s' hU hwin
  refine ⟨Subtype.val '' L, Subtype.val '' O, hL.image continuous_subtype_val,
    (P o).flow.isOpen_regularPart.isOpenMap_subtype_val _ hO, ?_, image_mono hLO, ?_⟩
  · rw [regularParabolicBall, dite_eq_left hz]
    exact image_mono hPL
  · rw [regularParabolicBall, dite_eq_left hz]
    exact image_mono hOP

/-- **(PL) over (B) alone**: `regularStarPathLiftingCore_of_children` with (K) proved. -/
theorem regularStarPathLiftingCore_of_starBoxLifting
    (hB : RegularStarBoxLiftingStatement.{u}) : RegularStarPathLiftingCoreStatement.{u} :=
  regularStarPathLiftingCore_of_children regularParabolicBallCompactNbhd hB

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (B) alone**: `nashRowLimitCurvatureRadiusFloor'_of_pathLiftingChildren` with (K)
proved. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_starBoxLifting
    (hB : RegularStarBoxLiftingStatement.{u}) : NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_pathLiftingChildren regularParabolicBallCompactNbhd hB

end RicciFlow.Bamler.Structure
