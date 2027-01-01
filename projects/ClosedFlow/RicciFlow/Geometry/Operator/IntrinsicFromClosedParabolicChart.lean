/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.ParabolicChart

/-! # Recovering the intrinsic heat law through the terminal time

A closed coordinate cylinder yields the actual within-time heat equation.
The same terminal face is retained when enlarging the past interval. Neither
conversion requires a future extension of the solution or metric.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Operator
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Schauder
open RicciFlow.Analysis.Parabolic.LocalCylinder
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The coordinate equation on a closed cylinder recovers the intrinsic heat
law with the same within-time derivative, including either time face. -/
theorem hasDerivWithinAt_heat_of_cylinder_equation
    {a b : ℝ} (g : ℝ → SmoothRiemannianMetric I M) (V : ℝ → M → ℝ) (α : M)
    (u : ℝ → M → ℝ)
    (p : ParabolicPoint (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u p.time))
    (hdt : DifferentiableWithinAt ℝ
      (fun t => u t (euclideanChartPoint (I := I) α p)) (Icc a b) p.time)
    (hp : (toEuclidean (E := E)).symm p.space ∈ (extChartAt I α).target)
    (hPDE : cylinderOperator a b (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      (fun t x => Matrix.of (fun i j =>
        parabolicChartPrincipalCoefficient (I := I) g α i j (parabolicPoint t x)))
      (fun t x => ∑ i, parabolicChartDriftCoefficient (I := I) g α i (parabolicPoint t x) •
        EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
      (parabolicEuclideanChartRepresentation I α u) p.time p.space =
      parabolicChartPotentialCoefficient (I := I) V α p *
        parabolicEuclideanChartRepresentation I α u p.time p.space) :
    HasDerivWithinAt (fun t => u t (euclideanChartPoint (I := I) α p))
      (laplacian (LeviCivita (g p.time)) (g p.time) (u p.time)
          (euclideanChartPoint (I := I) α p) +
        V p.time (euclideanChartPoint (I := I) α p) *
          u p.time (euclideanChartPoint (I := I) α p)) (Icc a b) p.time := by
  rw [cylinderOperator_euclideanChart_eq_intrinsic a b g α u p hu hp] at hPDE
  have heq : derivWithin (fun t => u t (euclideanChartPoint (I := I) α p))
      (Icc a b) p.time =
      laplacian (LeviCivita (g p.time)) (g p.time) (u p.time)
          (euclideanChartPoint (I := I) α p) +
        V p.time (euclideanChartPoint (I := I) α p) *
          u p.time (euclideanChartPoint (I := I) α p) := by
    simpa only [parabolicChartPotentialCoefficient, parabolicEuclideanChartRepresentation,
      euclideanChartPoint] using (sub_eq_iff_eq_add.mp hPDE).trans (add_comm _ _)
  exact heq ▸ hdt.hasDerivWithinAt

/-- Away from the lower cylinder face, the same intrinsic heat law holds
within any larger closed past interval with the unchanged terminal time. -/
theorem hasDerivWithinAt_heat_on_larger_interval_of_cylinder_equation
    {c a b : ℝ} (hca : c ≤ a)
    (g : ℝ → SmoothRiemannianMetric I M) (V : ℝ → M → ℝ) (α : M)
    (u : ℝ → M → ℝ)
    (p : ParabolicPoint (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (ht : p.time ∈ Ioc a b)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u p.time))
    (hdt : DifferentiableWithinAt ℝ
      (fun t => u t (euclideanChartPoint (I := I) α p)) (Icc a b) p.time)
    (hp : (toEuclidean (E := E)).symm p.space ∈ (extChartAt I α).target)
    (hPDE : cylinderOperator a b (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      (fun t x => Matrix.of (fun i j =>
        parabolicChartPrincipalCoefficient (I := I) g α i j (parabolicPoint t x)))
      (fun t x => ∑ i, parabolicChartDriftCoefficient (I := I) g α i (parabolicPoint t x) •
        EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
      (parabolicEuclideanChartRepresentation I α u) p.time p.space =
      parabolicChartPotentialCoefficient (I := I) V α p *
        parabolicEuclideanChartRepresentation I α u p.time p.space) :
    HasDerivWithinAt (fun t => u t (euclideanChartPoint (I := I) α p))
      (laplacian (LeviCivita (g p.time)) (g p.time) (u p.time)
          (euclideanChartPoint (I := I) α p) +
        V p.time (euclideanChartPoint (I := I) α p) *
          u p.time (euclideanChartPoint (I := I) α p)) (Icc c b) p.time := by
  have hsmall := hasDerivWithinAt_heat_of_cylinder_equation g V α u p hu hdt hp hPDE
  have heq : Ici a ∩ Icc c b = Icc a b := by
    ext t
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, hca.trans h.1, h.2⟩
  have hw : Icc a b ∈ 𝓝[Icc c b] p.time := by
    rw [← heq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ht.1)) self_mem_nhdsWithin
  exact hsmall.mono_of_mem_nhdsWithin hw

end RicciFlow.Geometry.Operator
