import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas
import Mathlib.Geometry.Manifold.ContMDiffMap

/-! # Inclusion of a smooth domain in an open neighborhood -/
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} [NeZero n] {K : Set M} (C : SmoothBoundaryAtlas I n K)

/-- The literal inclusion of a smooth domain into an open set containing it. -/
def inclusionOpen (U : TopologicalSpace.Opens M) (hU : K ⊆ U) :
    let _ := C.toChartedSpace
    C^∞⟮𝓡∂ n, K; I, U⟯ := by
  let _ := C.toChartedSpace
  refine ⟨fun x => ⟨x.val, hU x.property⟩, ?_⟩
  apply (ContMDiff.subtypeVal_comp_iff U _).mp
  exact C.contMDiff_subtype_val

@[simp] theorem inclusionOpen_apply_val (U : TopologicalSpace.Opens M) (hU : K ⊆ U)
    (x : K) : (C.inclusionOpen U hU x).val = x.val := rfl

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
