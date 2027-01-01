import Continuation.DeterminantCurvature.Bundle.TangentCoordChange

/-! Original manifold/model/simplex pullback slices. Source-only stage, not compiled. -/

noncomputable section

open Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

theorem fderiv_chartChange_eq_tangentCoordChange {x₀ x : M}
    (hx : x ∈ (extChartAt IM x₀).source) (hxi : ModelWithCorners.IsInteriorPoint IM x) :
    fderiv ℝ ((extChartAt IM x₀) ∘ (extChartAt IM x).symm) ((extChartAt IM x) x) =
      tangentCoordChange IM x x₀ x := by
  have hw : HasFDerivWithinAt ((extChartAt IM x₀) ∘ (extChartAt IM x).symm)
      (tangentCoordChange IM x x₀ x) (range IM) ((extChartAt IM x) x) := by
    have hy : x ∈ (extChartAt IM x).source ∩ (extChartAt IM x₀).source :=
      ⟨by simp, hx⟩
    simpa using hasFDerivWithinAt_tangentCoordChange (I := IM) (x := x) (y := x₀) (z := x) hy
  exact (hw.hasFDerivAt (mem_interior_iff_mem_nhds.mp hxi)).fderiv

end DifferentialGeometry
end
