/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedClockPotentialValue
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionStage
import RicciFlow.Bamler.MetricFlow.ConvergenceChart

/-! # The age-weighted derivative on an actual spacetime worldline -/
noncomputable section
open Set Filter Function DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- Local clock derivatives on regular charts are derivatives on the actual worldline
from the specified initial point. The same point is followed across changes of chart. -/
theorem age_weighted_derivative_on_surviving_clock_line {I : Set ℝ} {F : MetricFlow.{u} I}
    (ord : I.OrdConnected) (nontriv : I.Nontrivial)
    (compat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (n : ℕ) (W : ℝ) (v : F.SpaceTime → ℝ) (x : F.regularPart) (q : ℝ) (qi : I ∈ 𝓝 q) :
    let M := F.regularPartSpacetime ord nontriv compat
    q ∈ M.survivalTimes x →
    (∀ (φ : F.RegularChart) (y : φ.Carrier), q ∈ interior φ.times →
      ∃ d ≤ 0, HasDerivAt (fun r => ageWeightedClockPotentialValue n W r
        (pullFun φ id v (r,y))) d q) →
    ∃ d ≤ 0, HasDerivAt (fun r => ageWeightedClockPotentialValue n W r
      (v (M.survivalPoint x r).val)) d q := by
  intro M survives law
  have atQ := M.survivesTo_survivalPoint survives
  obtain ⟨_,⟨φ,rfl⟩,⟨⟨y,tm⟩,hit⟩⟩ := M.exists_mem_range (M.survivalPoint x q)
  have clock : (tm : ℝ) = q :=
    (congrArg M.time hit).trans atQ.time_eq
  have hqo : q ∈ φ.openTimes := clock ▸ tm.property
  let τ : φ.openTimes := ⟨q,hqo⟩
  have coe : tm = τ := Subtype.ext clock
  have chosen : φ.toRegularPartChart (y,τ) = M.survivalPoint x q := coe ▸ hit
  have chartNear : φ.times ∈ 𝓝 q := by simpa only [nhdsWithin_eq_nhds.mpr qi] using hqo.2
  obtain ⟨d,sign,hd⟩ := law φ y (mem_interior_iff_mem_nhds.mpr chartNear)
  have openNear : φ.openTimes ∈ 𝓝 q := by
    filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr chartNear)] with r hr
    exact ⟨interior_subset hr,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hr)⟩
  obtain ⟨l,u,qu,band⟩ := mem_nhds_iff_exists_Ioo_subset.mp openNear
  refine ⟨d,sign,hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds qu] with r hr
  have seg : uIcc q r ⊆ φ.openTimes := (ordConnected_Ioo.uIcc_subset qu hr).trans band
  have move := RicciFlowSpacetime.survivesTo_chart (𝓢 := M) ⟨φ,rfl⟩ y hqo (band hr) seg
  change M.SurvivesTo (φ.toRegularPartChart (y,τ)) r _ at move
  rw [chosen] at move
  have equal := congrArg Subtype.val (atQ.trans move).survivalPoint_eq
  apply congrArg (ageWeightedClockPotentialValue n W r)
  rw [SmoothConvergence.pullFun, dite_eq_left (band hr).1]
  refine (congrArg v equal).trans ?_
  apply congrArg v
  rfl

end RicciFlow.VolumeDichotomy
