/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.ParabolicChart

/-! # Recovering the actual intrinsic heat equation from the coordinate equation -/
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

/-- On an interior time slice, the exact coordinate heat equation implies the
actual intrinsic equation at the same chart point. Differentiability is supplied
by the smooth limit; no equation is hidden in that regularity premise. -/
theorem hasDerivAt_heat_of_cylinder_equation
    {a b : ℝ} (g : ℝ → SmoothRiemannianMetric I M) (V : ℝ → M → ℝ) (α : M)
    (u : ℝ → M → ℝ)
    (p : ParabolicPoint (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (ht : p.time ∈ Ioo a b)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u p.time))
    (hdt : DifferentiableAt ℝ (fun t => u t (euclideanChartPoint (I := I) α p)) p.time)
    (hp : (toEuclidean (E := E)).symm p.space ∈ (extChartAt I α).target)
    (hPDE : cylinderOperator a b (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      (fun t x => Matrix.of (fun i j =>
        parabolicChartPrincipalCoefficient (I := I) g α i j (parabolicPoint t x)))
      (fun t x => ∑ i, parabolicChartDriftCoefficient (I := I) g α i (parabolicPoint t x) •
        EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
      (parabolicEuclideanChartRepresentation I α u) p.time p.space =
      parabolicChartPotentialCoefficient (I := I) V α p *
        parabolicEuclideanChartRepresentation I α u p.time p.space) :
    HasDerivAt (fun t => u t (euclideanChartPoint (I := I) α p))
      (laplacian (LeviCivita (g p.time)) (g p.time) (u p.time)
          (euclideanChartPoint (I := I) α p) +
        V p.time (euclideanChartPoint (I := I) α p) *
          u p.time (euclideanChartPoint (I := I) α p)) p.time := by
  rw [cylinderOperator_euclideanChart_eq_intrinsic a b g α u p hu hp,
    derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at hPDE
  have heq : deriv (fun t => u t (euclideanChartPoint (I := I) α p)) p.time =
      laplacian (LeviCivita (g p.time)) (g p.time) (u p.time)
          (euclideanChartPoint (I := I) α p) +
        V p.time (euclideanChartPoint (I := I) α p) *
          u p.time (euclideanChartPoint (I := I) α p) := by
    simpa only [parabolicChartPotentialCoefficient, parabolicEuclideanChartRepresentation,
      euclideanChartPoint] using (sub_eq_iff_eq_add.mp hPDE).trans (add_comm _ _)
  exact heq ▸ hdt.hasDerivAt

end RicciFlow.Geometry.Operator
