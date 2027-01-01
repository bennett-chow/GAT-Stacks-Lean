/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoreBackward
import RicciFlow.Geometry.Operator.ParabolicChartSmoothness

/-! # Actual Euclidean equation of the same reflected core kernel -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Schauder
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Analysis.Heat.Evolving
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [CompactSpace N]

/-- The actual reflected core kernel satisfies the existing Euclidean cylinder
operator equation. Its principal and drift coefficients are those of the actual
original restricted metric, and its potential is the original volume rate. -/
theorem earlier_core_backward_cylinder_equation
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    {K : KernelFunction N} {a b T c d : ℝ} (hab : a < b) (hcd : c < d)
    (hG : LocallySmoothOn G (Icc a b)) (hK : IsEvolvingHeatKernel G a b K)
    (hT : T ≤ b) (had : a ≤ -d) (hcT : -c < T)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : ∀ r ∈ Icc a b,
      Diffeomorph.pullbackMetricCross ((G r).restrictOpen V) Φ = (g r).restrictOpen U)
    (x : N) (p : U)
    (z : ParabolicPoint (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hz : z.time ∈ Icc c d)
    (hy : (toEuclidean (E := E)).symm z.space ∈ (extChartAt I p).target) :
    cylinderOperator c d (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      (fun t y => Matrix.of (fun i j => parabolicChartPrincipalCoefficient
        (fun r => (g (-r)).restrictOpen U) p i j (parabolicPoint t y)))
      (fun t y => ∑ i, parabolicChartDriftCoefficient
        (fun r => (g (-r)).restrictOpen U) p i (parabolicPoint t y) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
      (parabolicEuclideanChartRepresentation I p
        (fun t y => K x T (Φ y).val (-t))) z.time z.space =
      parabolicChartPotentialCoefficient (I := I)
        (fun t (y : U) => volumeRateWithin g a b (-t) y.val) p z *
      parabolicEuclideanChartRepresentation I p
        (fun t y => K x T (Φ y).val (-t)) z.time z.space := by
  have hsp : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : U => K x T (Φ y).val (-z.time)) :=
    (earlier_core_backward_contMDiffOn hK.smooth hT had hcT U V Φ x).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨hz, mem_univ y⟩)
  apply RicciFlow.Geometry.Operator.cylinder_equation_of_intrinsic_heat_equation
    c d (fun r => (g (-r)).restrictOpen U)
    (fun t (y : U) => volumeRateWithin g a b (-t) y.val) p _ z hsp hy
    (uniqueDiffOn_Icc hcd z.time hz)
  exact earlier_core_backward_hasDerivWithinAt g G hab hG hK hT had hcT hz U V Φ hmetric x _
end RicciFlow.Analysis.Heat.Evolving
