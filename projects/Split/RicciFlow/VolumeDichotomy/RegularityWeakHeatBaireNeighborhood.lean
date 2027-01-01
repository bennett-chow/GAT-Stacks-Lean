/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeBaireNative

/-! # The spatial chart core can be chosen at every point before testing any times -/
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M]

/-- The interior of C is a neighborhood of the prescribed physical
point. The chart bump is identically one near all of C and is supported
strictly inside the actual chart target. -/
theorem exists_baire_heat_chart_core (x : M) :
    let e := extChartAt 𝓘(ℝ, E) x
    ∃ (χ : ContDiffBump (e x)) (C : Set M), IsCompact C ∧ x ∈ interior C ∧
      C ⊆ (chartAt E x).source ∧ e '' C ⊆ ball (e x) χ.rIn ∧
      closedBall (e x) χ.rOut ⊆ e.target := by
  intro e
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨δ,hδ,hδt⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds (mem_extChartAt_target x))
  let χ : ContDiffBump (e x) := ⟨δ/4,δ/2,by positivity,by linarith⟩
  have ho : closedBall (e x) χ.rOut ⊆ e.target :=
    (closedBall_subset_ball (by dsimp [χ]; linarith : χ.rOut < δ)).trans hδt
  have hU : (chartAt E x).source ∩ e ⁻¹' ball (e x) χ.rIn ∈ 𝓝 x := inter_mem
    ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
    ((continuousAt_extChartAt (I := 𝓘(ℝ, E)) x).preimage_mem_nhds
      (ball_mem_nhds _ χ.rIn_pos))
  obtain ⟨C,hCn,hC,hCU⟩ := exists_mem_nhds_isCompact_mapsTo continuous_id hU
  refine ⟨χ,C,hC,mem_interior_iff_mem_nhds.mpr hCn,fun y hy => (hCU hy).1,?_,ho⟩
  rintro y ⟨z,hz,rfl⟩
  exact (hCU hz).2

end RicciFlow.VolumeDichotomy
