/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses
import DifferentialGeometry.Geometry.Metric.Completeness

/-! # Reference-slice displacement and actual transported balls -/
noncomputable section
open Set TopologicalSpace DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow
open scoped Manifold Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- A small displacement in an open regular chart gives a point in the actual initial
spacetime slice ball whose worldline reaches the prescribed later chart point. -/
theorem regular_chart_transport_from_reference_displacement {I : Set ℝ} {F : MetricFlow.{u} I}
    (ord : I.OrdConnected) (nontriv : I.Nontrivial)
    (compat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (φ : F.RegularChart) (V : Opens φ.Carrier) (x y : V) {s t r : ℝ}
    (seg : uIcc s t ⊆ φ.openTimes)
    (short : riemannianEDistOf ((φ.metric s).restrictOpen V) x y < ENNReal.ofReal r) :
    let S := F.regularPartSpacetime ord nontriv compat
    let hs : s ∈ φ.openTimes := seg left_mem_uIcc
    let ht : t ∈ φ.openTimes := seg right_mem_uIcc
    ∃ z ∈ S.sliceBall (φ.toRegularPartChart (x.val,⟨s,hs⟩)) r,
      S.SurvivesTo z t (φ.toRegularPartChart (y.val,⟨t,ht⟩)) := by
  intro S hs ht
  refine ⟨φ.toRegularPartChart (y.val,⟨s,hs⟩),⟨rfl,?_⟩,?_⟩
  · have cmp := S.sliceEDist_le (φ := φ.toRegularPartChart) ⟨φ,rfl⟩ x.val y.val ⟨s,hs⟩ rfl
    exact cmp.trans_lt ((riemannianEDistOf_le_restrictOpen (φ.metric s) V x y).trans_lt short)
  · exact RicciFlowSpacetime.survivesTo_chart (𝓢 := S) ⟨φ,rfl⟩ y.val hs ht seg

end RicciFlow.VolumeDichotomy
