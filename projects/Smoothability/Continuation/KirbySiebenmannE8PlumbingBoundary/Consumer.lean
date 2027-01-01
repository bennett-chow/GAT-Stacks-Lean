import Continuation.KirbySiebenmannE8PlumbingBoundary.All

/-! The actual branch seam in the preferred four-half-space and boundary three-space charts. -/
noncomputable section
open Smoothability.EightPlumbing

example :
    let p := branchSeamPoint
    let q : exposedFaces := ⟨p, branchSeamPoint_mem_exposedFaces⟩
    ((plumbingChartedSpace.chartAt p) p).val.2.2 = 0 ∧
      q ∈ (exposedFacesChartedSpace.chartAt q).source := by
  refine ⟨(plumbingChartedSpace_exposed_iff _ _ (plumbingChartedSpace.mem_chart_source _)).mp
    branchSeamPoint_mem_exposedFaces, exposedFacesChartedSpace.mem_chart_source _⟩
