/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.EuclideanOperatorBridge
import DifferentialGeometry.Analysis.Schauder.Parabolic.Chart.Operator

/-! # The actual metric heat equation in closed-time Euclidean cylinders -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Operator
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Schauder
open RicciFlow.Analysis.Parabolic.LocalCylinder
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The closed-time cylinder operator for the actual inverse-metric and
Christoffel coefficients is the actual within-time derivative minus the metric
Laplacian, at the same chart point. No future time extension is used. -/
theorem cylinderOperator_euclideanChart_eq_intrinsic
    (a b : ℝ) (g : ℝ → SmoothRiemannianMetric I M) (α : M)
    (u : ℝ → M → ℝ)
    (p : ParabolicPoint (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u p.time))
    (hp : (toEuclidean (E := E)).symm p.space ∈ (extChartAt I α).target) :
    cylinderOperator a b (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      (fun t x => Matrix.of (fun i j =>
        parabolicChartPrincipalCoefficient (I := I) g α i j (parabolicPoint t x)))
      (fun t x => ∑ i, parabolicChartDriftCoefficient (I := I) g α i (parabolicPoint t x) •
        EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
      (parabolicEuclideanChartRepresentation I α u) p.time p.space =
      derivWithin (fun t => u t (euclideanChartPoint (I := I) α p)) (Icc a b) p.time -
        laplacian (LeviCivita (g p.time)) (g p.time) (u p.time)
          (euclideanChartPoint (I := I) α p) := by
  rw [cylinderOperator_eq_time_sub_euclidean_terms a b
    (fun t x => Matrix.of (fun i j =>
      parabolicChartPrincipalCoefficient (I := I) g α i j (parabolicPoint t x)))
    (fun t x i => parabolicChartDriftCoefficient (I := I) g α i (parabolicPoint t x))
    (parabolicEuclideanChartRepresentation I α u) p]
  have h := parabolicVariableMatrixLap_add_driftTerm_eq_laplacian_in_euclideanChart
    (I := I) g α u p hu hp
  change derivWithin (fun t => u t (euclideanChartPoint (I := I) α p)) (Icc a b) p.time -
    DifferentialGeometry.Analysis.Parabolic.Euclidean.parabolicVariableMatrixLap
      (parabolicChartPrincipalCoefficient (I := I) g α)
      (parabolicEuclideanChartRepresentation I α u) p -
    DifferentialGeometry.Analysis.Parabolic.Euclidean.parabolicDriftTerm
      (parabolicChartDriftCoefficient (I := I) g α)
      (parabolicEuclideanChartRepresentation I α u) p = _
  rw [← h]
  ring

/-- An actual heat equation with potential transfers to the same coordinate
cylinder operator, using the derivative within the original closed interval. -/
theorem cylinder_equation_of_intrinsic_heat_equation
    (a b : ℝ) (g : ℝ → SmoothRiemannianMetric I M) (V : ℝ → M → ℝ) (α : M)
    (u : ℝ → M → ℝ)
    (p : ParabolicPoint (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u p.time))
    (hp : (toEuclidean (E := E)).symm p.space ∈ (extChartAt I α).target)
    (huniq : UniqueDiffWithinAt ℝ (Icc a b) p.time)
    (hPDE : HasDerivWithinAt (fun t => u t (euclideanChartPoint (I := I) α p))
      (laplacian (LeviCivita (g p.time)) (g p.time) (u p.time)
          (euclideanChartPoint (I := I) α p) +
        V p.time (euclideanChartPoint (I := I) α p) *
          u p.time (euclideanChartPoint (I := I) α p)) (Icc a b) p.time) :
    cylinderOperator a b (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      (fun t x => Matrix.of (fun i j =>
        parabolicChartPrincipalCoefficient (I := I) g α i j (parabolicPoint t x)))
      (fun t x => ∑ i, parabolicChartDriftCoefficient (I := I) g α i (parabolicPoint t x) •
        EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
      (parabolicEuclideanChartRepresentation I α u) p.time p.space =
      parabolicChartPotentialCoefficient (I := I) V α p *
        parabolicEuclideanChartRepresentation I α u p.time p.space := by
  rw [cylinderOperator_euclideanChart_eq_intrinsic a b g α u p hu hp,
    hPDE.derivWithin huniq]
  simp only [add_sub_cancel_left, parabolicChartPotentialCoefficient,
    parabolicEuclideanChartRepresentation, euclideanChartPoint]

end RicciFlow.Geometry.Operator
