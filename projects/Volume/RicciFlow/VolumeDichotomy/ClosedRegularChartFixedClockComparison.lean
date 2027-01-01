/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChart
import RicciFlow.Bamler.Spacetime.RegularPartSpacetime

/-! # Fixed spatial coordinates on a common physical clock line -/
noncomputable section
open Set Filter Function DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- At a common point of compatible regular charts, all scalar observations of the
two fixed spatial coordinates agree on a time neighborhood. -/
theorem regular_chart_fixed_clock_observations_agree {I : Set ℝ} {F : MetricFlow.{u} I}
    (φ ψ : F.RegularChart) (comp : φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    {t : ℝ} (a : t ∈ interior φ.times) (b : t ∈ interior ψ.times)
    (x : φ.Carrier) (y : ψ.Carrier)
    (point : φ.toSpaceTime (x, ⟨t, interior_subset a⟩) =
      ψ.toSpaceTime (y, ⟨t, interior_subset b⟩))
    (v : F.SpaceTime → ℝ) :
    (fun r => pullFun φ id v (r,x)) =ᶠ[𝓝 t] fun r => pullFun ψ id v (r,y) := by
  let u : φ.openTimes := ⟨t,interior_subset a,mem_nhdsWithin_of_mem_nhds
    (mem_interior_iff_mem_nhds.mp a)⟩
  let w : ψ.openTimes := ⟨t,interior_subset b,mem_nhdsWithin_of_mem_nhds
    (mem_interior_iff_mem_nhds.mp b)⟩
  obtain ⟨e,U,J,_,hit,base,nb,src,dst,_,_,coord⟩ :=
    comp (x,u) (y,w) (Subtype.ext point)
  change e x = y at base
  have time : I ∈ 𝓝 t := mem_of_superset (mem_interior_iff_mem_nhds.mp a) φ.times_subset
  have near : J ∈ 𝓝 t := by simpa only [u,nhdsWithin_eq_nhds.mpr time] using nb
  filter_upwards [near] with r hr
  have eq := congrArg Subtype.val (coord x hit r (src hr) (dst hr) hr)
  change φ.toSpaceTime (x,⟨r,(src hr).1⟩) = ψ.toSpaceTime (e x,⟨r,(dst hr).1⟩) at eq
  rw [base] at eq
  simpa only [SmoothConvergence.pullFun,dite_eq_left (src hr).1,dite_eq_left (dst hr).1,
    id_eq] using congrArg v eq

end RicciFlow.VolumeDichotomy
