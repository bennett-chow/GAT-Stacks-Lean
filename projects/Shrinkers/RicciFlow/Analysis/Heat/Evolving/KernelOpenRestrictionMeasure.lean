/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.OpenSubtypeVolume
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure

/-! # Conjugate-measure transport through an open inclusion

This identity concerns the actual volume density and equal-time Dirac measure
of a raw kernel function. It does not assert an ambient heat-kernel contract.
-/

set_option autoImplicit false
noncomputable section
open Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The inclusion pushes the restricted kernel measure to the restriction of
the original measure, including its actual equal-time Dirac branch. -/
theorem conjugateKernelMeasure_map_restrictOpen
    [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (U : TopologicalSpace.Opens M) [CompactSpace U] (t s : ℝ) (x : U) :
    Measure.map (Subtype.val : U → M)
      (conjugateKernelMeasure (fun r => (g r).restrictOpen U)
        (fun x t y s => K x t y s) t x s) =
      (conjugateKernelMeasure g K t (x : M) s).restrict (U : Set M) := by
  classical
  by_cases h : s = t
  · subst s
    simp only [conjugateKernelMeasure_self]
    rw [Measure.map_dirac' continuous_subtype_val.measurable,
      restrict_dirac' U.isOpen.measurableSet]
    exact (ite_eq_left x.property).symm
  · simp only [conjugateKernelMeasure, ite_eq_right h, sliceVolume]
    exact RicciFlow.Geometry.Measure.riemannianVolumeMeasure_map_withDensity_restrictOpen
      (g s) U (fun y => ENNReal.ofReal (K x t y s))

end RicciFlow.Analysis.Heat.Evolving
