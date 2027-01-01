/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityGradientMeasurableBasic
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator

/-! # Borel gradient energy on a genuine smooth metric slab

The coordinate is only continuous in time at each point and smooth in space
at each time. No joint continuity or joint smoothness of its derivatives is
assumed. The metric has the usual local smooth-extension property on its slab.
-/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

/-- Local smoothness of the actual metric gives precisely the fixed-chart
coefficient measurability needed by the separate-regularity argument. -/
theorem measurable_gradient_energy_on_closed_band
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b : ℝ}
    (hG : MetricFamilyLocallySmoothOn G a b) (v : ℝ → M → ℝ)
    (ht : ∀ y, ContinuousOn (fun t => v t y) (Icc a b))
    (hs : ∀ t ∈ Icc a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v t)) :
    Measurable (fun z : Icc a b × M => normGradSqFun (G z.1.val) (v z.1.val) z.2) := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace 𝓘(ℝ, E) M
  apply measurable_gradient_energy_of_samples (fun t : Icc a b => G t.val)
    (fun t : Icc a b => v t.val)
  · intro y
    exact (ht y).comp_continuous continuous_subtype_val (fun t => t.property) |>.measurable
  · intro t
    exact hs t.val t.property
  · intro x i j
    have hz : extChartAt 𝓘(ℝ, E) x x ∈ interior (extChartAt 𝓘(ℝ, E) x).target := by
      rw [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).interior_eq]
      exact mem_extChartAt_target x
    have hc : ContinuousOn (fun z : ℝ × E => chartInvGramOnE (G z.1) x i j z.2)
        (Icc a b ×ˢ interior (extChartAt 𝓘(ℝ, E) x).target) :=
      (chartInvGramOnE_contDiffOn_of_contMDiffOn G hG.contMDiffOn x i j).continuousOn
    have hmap : Continuous (fun t : Icc a b =>
        (t.val, extChartAt 𝓘(ℝ, E) x x)) := continuous_subtype_val.prodMk continuous_const
    have hcomp := hc.comp_continuous hmap (fun t => ⟨t.property, hz⟩)
    have hsrc : x ∈ (extChartAt 𝓘(ℝ, E) x).source := by
      simpa only [extChartAt_source_eq_chartAt_source] using mem_chart_source E x
    simpa only [Function.comp_def, chartInvGramOnE_def,
      (extChartAt 𝓘(ℝ, E) x).left_inv hsrc] using hcomp.measurable

/-- Pointwise caloricity supplies the time continuity, including the ends of
the test band. The conclusion therefore applies to the actual single-coordinate
tests without an additional spacetime regularity hypothesis. -/
theorem measurable_heat_gradient_energy_on_closed_band
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b : ℝ}
    (hG : MetricFamilyLocallySmoothOn G a b) (v : ℝ → M → ℝ)
    (hs : ∀ t ∈ Icc a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v t))
    (hh : ∀ t ∈ Icc a b, ∀ x, HasDerivAt (fun s => v s x)
      (laplacian (LeviCivita (G t)) (G t) (v t) x) t) :
    Measurable (fun z : Icc a b × M => normGradSqFun (G z.1.val) (v z.1.val) z.2) :=
  measurable_gradient_energy_on_closed_band hG v
    (fun x t ht => (hh t ht x).continuousAt.continuousWithinAt) hs

end RicciFlow.VolumeDichotomy
