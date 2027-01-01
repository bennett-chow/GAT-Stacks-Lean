/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.PositiveRicci

/-! # A uniform Ricci pinching coefficient on one compact metric

The time-zero package in the underlying library is applied to constant families
of tensors. No Ricci flow or evolution hypothesis enters this initial estimate.
-/

noncomputable section

open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.InitialRicciPinching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompactSpace M] [T2Space M] [Nonempty M]

/-- Strict positivity of the Ricci tensor gives one positive coefficient
for the whole compact manifold, measured against its actual scalar curvature. -/
theorem exists_uniform_coefficient
    (g : SmoothRiemannianMetric I M)
    (hpos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < metricRicciAt g x (vec2 v v)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 3 ∧
      ∀ (x : M) (v : TangentSpace I x),
        ε * metricScalarAt g x * g.inner x v v ≤ metricRicciAt g x (vec2 v v) := by
  let ric : TwoTensorFamily (I := I) (M := M) :=
    fun _ x v w => metricRicciAt g x (vec2 v w)
  let data : MetricRicciData (I := I) (fun _ => g) ric :=
    { K := DifferentialGeometry.Geometry.Curvature.metricCurvatureSections g
      ricci_eq := by
        intro x v w
        simp [ric, DifferentialGeometry.Geometry.Curvature.metricCurvatureSections] }
  have hdata : MetricRicciPos data := by
    intro x v hv
    simpa [data, DifferentialGeometry.Geometry.Curvature.metricCurvatureSections] using
      hpos x v hv
  obtain ⟨ε, hε, hε3, hcone⟩ :=
    pinchInitialLt_pos (scalar := fun _ x => metricScalarAt g x) data hdata
      (metricScalar_smooth g).continuous
  refine ⟨ε, hε, hε3, fun x v => ?_⟩
  exact sub_nonneg.mp (hcone x v)
-- End of exists_uniform_coefficient

end RicciFlow.Geometry.InitialRicciPinching
