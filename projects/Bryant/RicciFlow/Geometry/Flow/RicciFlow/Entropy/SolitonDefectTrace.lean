/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.RicciHessianCoercivity

/-! # The trace of the Ricci-Hessian soliton defect -/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- The actual Ricci-Hessian shift has the scalar/Laplacian trace expected
in the shrinking-soliton identities, for every real metric shift. -/
theorem ricciHessian_shift_trace_eq
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (c : ℝ) (x : M) :
    metricTracePair0SAt g (metricRicciAt g x + hessTensorAt g f x - c • metricTensor0S g x) =
      metricScalarAt g x + laplacian (LeviCivita g) g f x - c * (Module.finrank ℝ E : ℝ) := by
  have hh := (scalarLap_smooth (metricCov g) (metricCov_smooth g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) f hf).eq_trace (x := x)
  change laplacian (LeviCivita g) g f x =
    metricTracePair0SAt g (hessianSec (metricCov g) (metricCov_smooth g) f hf x) at hh
  rw [hessianSec_eq_hessTensorAt] at hh
  rw [metricTracePair0SAt_sub, metricTracePair0SAt_add, metricTracePair0SAt_smul,
    metricTracePair0SAt_metric, ← hh]
  rfl

/-- The square of the scalar/Laplacian defect is controlled by dimension
times the full intrinsic tensor defect square. Dimension zero is included. -/
theorem ricciHessian_shift_trace_sq_le
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (c : ℝ) (x : M) :
    (metricScalarAt g x + laplacian (LeviCivita g) g f x - c * (Module.finrank ℝ E : ℝ)) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * normSq0S g x 2
        (metricRicciAt g x + hessTensorAt g f x - c • metricTensor0S g x) := by
  rw [← ricciHessian_shift_trace_eq g hf c x]
  simpa only [CoordinateIdx, Fintype.card_fin] using
    metricTracePair0SAt_sq_le_card_mul_normSq0S g (coordinateFrameAtToBasis (I := I) x)
      (fun i j => inverseMetricFlatModelInChartComponent g x i j (extChartAt I x x))
      (Tensor.Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center g x)
      (metricRicciAt g x + hessTensorAt g f x - c • metricTensor0S g x)

end DifferentialGeometry.PDE.RicciFlow.Entropy
