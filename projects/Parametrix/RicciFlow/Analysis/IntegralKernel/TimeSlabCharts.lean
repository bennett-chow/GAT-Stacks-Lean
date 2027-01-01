/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.AmbientEndpointJets
import Mathlib.Order.Interval.Set.ProjIcc

/-! # Actual spacetime charts into a compact time carrier -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace MeasureTheory
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Clamp only the time coordinate to make a total map to the compact
carrier. On its open interior this is the actual spacetime inverse chart. -/
def timeSlabChart (A B : ℝ) (hAB : A ≤ B) (c : M) (u : ℝ × E) : Icc A B × M :=
  (projIcc A B hAB u.1, (extChartAt I c).symm u.2)

/-- On the closed carrier times the embedded chart is exactly the original
time-preserving spacetime inverse chart. -/
theorem timeSlabEmbedding_timeSlabChart_eq
    (A B : ℝ) (hAB : A ≤ B) (c : M) {u : ℝ × E} (hu : u.1 ∈ Icc A B) :
    timeSlabEmbedding A B (timeSlabChart (I := I) A B hAB c u) =
      spacetimeChartPoint (I := I) c u := by
  simp only [timeSlabChart, projIcc_of_mem hAB hu, timeSlabEmbedding, spacetimeChartPoint]

/-- On an interior coordinate neighborhood the actual chart and compact
carrier chart agree locally, so their ordinary derivatives agree. -/
theorem timeSlabChart_eventuallyEq
    (A B : ℝ) (hAB : A ≤ B) (c : M) {u : ℝ × E} (hu : u.1 ∈ Ioo A B) :
    (fun v => timeSlabEmbedding A B (timeSlabChart (I := I) A B hAB c v)) =ᶠ[𝓝 u]
      spacetimeChartPoint (I := I) c := by
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hu] with v hv
  exact timeSlabEmbedding_timeSlabChart_eq A B hAB c ⟨hv.1.le, hv.2.le⟩

/-- Actual later-endpoint derivatives are unchanged by the carrier
totalization on every interior time coordinate. -/
theorem iteratedFDeriv_timeSlabChart_left
    (A B : ℝ) (hAB : A ≤ B) (c : M) (R : (ℝ × M) → (ℝ × M) → ℝ)
    (z : ℝ × M) {u : ℝ × E} (hu : u.1 ∈ Ioo A B) (k : ℕ) :
    iteratedFDeriv ℝ k
      (fun v => R (timeSlabEmbedding A B (timeSlabChart (I := I) A B hAB c v)) z) u =
      iteratedFDeriv ℝ k (fun v => R (spacetimeChartPoint (I := I) c v) z) u := by
  exact (((timeSlabChart_eventuallyEq A B hAB c hu).fun_comp (fun p => R p z)).iteratedFDeriv
    (𝕜 := ℝ) k).eq_of_nhds

/-- Actual earlier-endpoint derivatives have the same neighborhood equality. -/
theorem iteratedFDeriv_timeSlabChart_right
    (A B : ℝ) (hAB : A ≤ B) (c : M) (R : (ℝ × M) → (ℝ × M) → ℝ)
    (z : ℝ × M) {u : ℝ × E} (hu : u.1 ∈ Ioo A B) (k : ℕ) :
    iteratedFDeriv ℝ k
      (fun v => R z (timeSlabEmbedding A B (timeSlabChart (I := I) A B hAB c v))) u =
      iteratedFDeriv ℝ k (fun v => R z (spacetimeChartPoint (I := I) c v)) u := by
  exact (((timeSlabChart_eventuallyEq A B hAB c hu).fun_comp (R z)).iteratedFDeriv
    (𝕜 := ℝ) k).eq_of_nhds

end MeasureTheory
