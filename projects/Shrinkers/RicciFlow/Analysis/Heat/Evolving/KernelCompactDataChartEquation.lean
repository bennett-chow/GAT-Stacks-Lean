/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelCompactDataClosedRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelCompactDataEquation
import RicciFlow.Analysis.Parabolic.LocalCylinder.ClosedEquationExtension
import RicciFlow.Geometry.Metric.Family.ForwardChartCoefficients

/-! # The actual compact-data equation through original closed time faces -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Parabolic.LocalCylinder RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s c d : ℝ}

/-- The actual original compact-data evolution satisfies the exact original
Euclidean cylinder equation on every closed slab separated from its initial time,
including the original final endpoint. -/
theorem compactDataEvolution_chart_equation
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (hforward : ∀ r ∈ Ioo s b, ∀ x y, HasDerivWithinAt (fun t => K x t y s)
      (laplacian (LeviCivita (g r)) (g r) (fun z => K z r y s) x) (Icc s b) r)
    (hg : LocallySmoothOn g (Icc c d)) (has : a ≤ s)
    (hsc : s < c) (hcd : c < d) (hdb : d ≤ b)
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (p : M) :
    ∀ t ∈ Icc c d, ∀ x ∈ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target),
      cylinderOperator c d (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
        (fun t x => Matrix.of (fun i j => parabolicChartPrincipalCoefficient
          g p i j (parabolicPoint t x)))
        (fun t x => ∑ i, parabolicChartDriftCoefficient g p i (parabolicPoint t x) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
        (parabolicEuclideanChartRepresentation I p (compactDataEvolution g K s f)) t x = 0 := by
  have hs := contDiffOn_compactDataEvolution_chart (g := g) hK has hsc hcd hdb hf hc p
  have hcoeff := forward_chart_coefficients_contDiffOn g hcd hg p
  apply cylinderOperator_eq_zero_closed_of_interior hcd
    ((isOpen_extChartAt_target p).preimage (toEuclidean (E := E)).symm.continuous)
    (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
    (fun t x => Matrix.of (fun i j => parabolicChartPrincipalCoefficient
      g p i j (parabolicPoint t x)))
    (fun t x => ∑ i, parabolicChartDriftCoefficient g p i (parabolicPoint t x) •
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
    (parabolicEuclideanChartRepresentation I p (compactDataEvolution g K s f))
    hs hcoeff.1 hcoeff.2
  intro t ht x hx
  have hid := RicciFlow.Geometry.Operator.cylinderOperator_euclideanChart_eq_intrinsic
    c d g p (compactDataEvolution g K s f) (parabolicPoint t x)
    (contMDiff_compactDataEvolution_slice (g := g) hK has
      (hsc.trans ht.1) (ht.2.le.trans hdb) hf hc) hx
  simp only [parabolicPoint_time, parabolicPoint_space] at hid
  rw [hid]
  have hd := hasDerivAt_compactDataEvolution hK hforward has
    ⟨hsc.trans ht.1, ht.2.trans_le hdb⟩ hf hc (euclideanChartPoint (I := I) p (parabolicPoint t x))
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hcd t ⟨ht.1.le, ht.2.le⟩), sub_self]

end RicciFlow.Analysis.Heat.Evolving
