import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryDiskRimFibreOF1Applications

/-!
# The lateral face of an edge block

Ricci Flow Stacks Project, Chapters 19–20.
Lean 4.35.0-rc3, mathlib c55e6e786f49471c72fbddbec5415808896aec1e,
DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
-/

open Set DifferentialGeometry.Topology DifferentialGeometry.Geometry.Collapse

namespace RicciFlowStacksProject

/-- Once an embedded circle lies in the embedded rim, it fills that rim. -/
theorem circle_fills_disk_rim {X : Type*} [TopologicalSpace X]
    {circle : Circle → X} {rim : CellBoundary 2 → X}
    (hc : Topology.IsEmbedding circle) (hr : Topology.IsEmbedding rim)
    (h : range circle ⊆ range rim) : range circle = range rim := by
  exact circle_range_eq_boundary_EFE hc hr h

end RicciFlowStacksProject

-- The geometric theorem gives the equality on the adjusted blocks themselves.
#print BoundaryGaf02ChainE.diskRim_v2_OF1
#print axioms BoundaryGaf02ChainE.diskRim_v2_OF1
#print axioms RicciFlowStacksProject.circle_fills_disk_rim
