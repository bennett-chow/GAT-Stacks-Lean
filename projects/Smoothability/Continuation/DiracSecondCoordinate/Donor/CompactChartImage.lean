import Continuation.SpinCCompatibility.Donor.ChartTarget

/-! Selected literal chart-derivative producers; no higher Sobolev carrier assumed. -/
noncomputable section
open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
lemma image_extChartAt_compact_subset_target_of_subset
    {K : Set M} {α : M}
    (hK_compact : IsCompact K) (hK_sub : K ⊆ (chartAt H α).source) :
    IsCompact ((extChartAt I α) '' K) ∧
      (extChartAt I α) '' K ⊆ (extChartAt I α).target := by
  refine ⟨?_, ?_⟩
  · have hsub : K ⊆ (extChartAt I α).source := by
      intro x hx
      rw [extChartAt_source]
      exact hK_sub hx
    have hcont : ContinuousOn (extChartAt I α) K :=
      (continuousOn_extChartAt α).mono hsub
    exact hK_compact.image_of_continuousOn hcont
  · rintro y ⟨x, hx, rfl⟩
    have hxsrc : x ∈ (extChartAt I α).source := by
      rw [extChartAt_source]
      exact hK_sub hx
    exact (extChartAt I α).map_source hxsrc

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
