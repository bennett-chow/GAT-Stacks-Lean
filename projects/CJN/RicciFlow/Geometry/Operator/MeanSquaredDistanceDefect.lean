/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.SquaredDistanceDefect
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Constant shifts of a potential and the corresponding scalar-defect mean. -/

noncomputable section
open Manifold MeasureTheory
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Adding a spatial constant leaves the gradient unchanged and shifts the
squared-distance defect by minus four times that constant. -/
theorem squaredDistanceDefect_add_const (g : SmoothRiemannianMetric I M)
    {h : M → ℝ} {y : M} (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h y) (a : ℝ) :
    squaredDistanceDefect g (fun z => h z + a) y = squaredDistanceDefect g h y - 4 * a := by
  have hgrad : gradFun g (fun z => h z + a) y = gradFun g h y := by
    simpa only [one_mul, zero_mul, add_zero, one_smul, zero_smul] using
      gradFun_affine_two g 1 0 a hh hh
  unfold squaredDistanceDefect normGradSqFun
  rw [hgrad]
  ring

/-- The scalar-defect mean has the same exact shift under any probability
measure. Integrability of the original defect is the only integral hypothesis. -/
theorem integral_squaredDistanceDefect_add_const [MeasurableSpace M]
    (g : SmoothRiemannianMetric I M) (μ : Measure M) [IsProbabilityMeasure μ]
    {h : M → ℝ} (hh : MDifferentiable I 𝓘(ℝ, ℝ) h)
    (hi : Integrable (squaredDistanceDefect g h) μ) (a : ℝ) :
    (∫ y, squaredDistanceDefect g (fun z => h z + a) y ∂μ) =
      (∫ y, squaredDistanceDefect g h y ∂μ) - 4 * a := by
  simp_rw [squaredDistanceDefect_add_const g (hh _) a]
  rw [integral_sub hi (integrable_const _), integral_const]
  simp

end RicciFlow.Geometry.Operator
