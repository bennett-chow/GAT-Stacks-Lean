/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovariantGreen

/-! The actual rough covariant Laplacian is formally self-adjoint for
its own tensor metric and Riemannian volume on a closed manifold. -/

noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Formal self-adjointness of the rough Laplacian on actual smooth
covariant tensors, including dimension zero. -/
theorem integral_inner_roughLap_eq (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A B : Tensor0SField (I := I) (M := M) ∞ s) :
    (∫ x, inner0S g x s (roughLap0SField g A x) (B x)
      ∂riemannianVolumeMeasure I M g) =
      ∫ x, inner0S g x s (A x) (roughLap0SField g B x)
        ∂riemannianVolumeMeasure I M g := by
  have hA := integral_metricNabla_eq_neg_covDiv g A (metricNabla0S g B)
  have hB := integral_metricNabla_eq_neg_covDiv g B (metricNabla0S g A)
  have hsym : (∫ x, inner0S g x (s + 1) (metricNabla0S g A x) (metricNabla0S g B x)
      ∂riemannianVolumeMeasure I M g) =
      ∫ x, inner0S g x (s + 1) (metricNabla0S g B x) (metricNabla0S g A x)
        ∂riemannianVolumeMeasure I M g := by
    apply integral_congr_ae
    filter_upwards [] with x
    exact inner0S_comm g x (s + 1) _ _
  rw [hA, hB] at hsym
  have he := neg_injective hsym
  calc
    _ = ∫ x, inner0S g x s (B x) (roughLap0SField g A x)
        ∂riemannianVolumeMeasure I M g := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact inner0S_comm g x s _ _
    _ = _ := he.symm

end RicciFlow.Geometry.Operator
