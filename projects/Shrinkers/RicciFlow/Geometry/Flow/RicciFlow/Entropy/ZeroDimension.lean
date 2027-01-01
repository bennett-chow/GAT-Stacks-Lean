/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DensityFunctionals
import RicciFlow.Geometry.Operator.Gradient.ZeroDimension
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm

/-! # Vanishing density energy in dimension zero -/

set_option autoImplicit false
noncomputable section
open Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The actual Perelman energy is zero for every density and scale in
zero dimension, without positivity, normalization or regularity assumptions. -/
theorem densityPerelmanEnergy_eq_zero_of_finrank_eq_zero
    (hn : Module.finrank ℝ E = 0) (g : SmoothRiemannianMetric I M)
    (τ : ℝ) (u : M → ℝ) : densityPerelmanEnergy g τ u = 0 := by
  simp only [densityPerelmanEnergy, normGradSqFun_eq_zero_of_finrank_eq_zero hn,
    metricScalarAt_eq_zero_of_finrank_eq_zero g hn, add_zero, mul_zero, integral_zero]

end DifferentialGeometry.PDE.RicciFlow.Entropy
