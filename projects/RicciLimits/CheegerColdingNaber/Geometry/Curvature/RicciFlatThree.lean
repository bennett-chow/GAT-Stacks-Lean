/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita

/-! Actual three-dimensional Ricci-flat curvature vanishes. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- In dimension three the actual Ricci tensor determines the full curvature. -/
theorem metricRm04At_eq_zero_of_ricciTensor_eq_zero_finrank_three
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3) (x : M)
    (hRic : ∀ v w : TangentSpace I x, ricciTensor g x v w = 0) :
    metricRm04At g x = 0 := by
  ext v
  have hv : v = vec4 (I := I) (v 0) (v 1) (v 2) (v 3) := by
    ext i
    fin_cases i <;> rfl
  rw [hv]
  change metricRm04StandardAt g x (v 0) (v 1) (v 2) (v 3) = 0
  rw [metricRm04StdAt_eq_ricci3 g x hdim]
  simp only [metricRicciAt_apply_eq_ricciTensor, hRic,
    metricScalarAt_eq_zero_of_ricciTensor_eq_zero g x hRic]
  ring

end DifferentialGeometry.Geometry.Curvature
