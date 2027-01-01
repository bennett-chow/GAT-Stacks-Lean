/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Curvature.Riemann.Basic.Field

/-! # The smooth clock-preserving suspension of a spatial negative gradient

For the canonical time-product metric, the clock gradient is the time field.
The full spacetime gradient is projected off that field before subtraction.
-/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Time field minus the horizontal part of the gradient. -/
def clockGradientSuspension (g : SmoothRiemannianMetric I M) (clock F : M → ℝ)
    (x : M) : TangentSpace I x :=
  (1 + mvfderiv I clock x (gradientFun g F x)) • gradientFun g clock x - gradientFun g F x

/-- This construction is a genuine smooth vector field for smooth data. -/
theorem contMDiff_clockGradientSuspension (g : SmoothRiemannianMetric I M)
    {clock F : M → ℝ} (hc : ContMDiff I (𝓘(ℝ)) ∞ clock)
    (hF : ContMDiff I (𝓘(ℝ)) ∞ F) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, clockGradientSuspension g clock F x⟩ : TangentBundle I M)) := by
  intro x
  have hT := gradientFun_contMDiffAt g (hc x)
  have hV := gradientFun_contMDiffAt g (hF x)
  have hpair := Curvature.CovariantDerivative.metric_inner_contMDiffAt g hT hV le_rfl
  have hcoef : ContMDiffAt I (𝓘(ℝ)) ∞
      (fun y => 1 + mvfderiv I clock y (gradientFun g F y)) x := by
    have hone : ContMDiffAt I (𝓘(ℝ)) ∞ (fun _ : M => (1 : ℝ)) x := contMDiffAt_const
    apply (hone.add hpair).congr_of_eventuallyEq
    filter_upwards [] with y
    exact congrArg (fun r : ℝ => 1 + r)
      (inner_gradientFun g clock y (gradientFun g F y)).symm
  apply ((hcoef.smul_section hT).sub_section hV).congr_of_eventuallyEq
  filter_upwards [] with y
  rfl

/-- A unit clock gradient makes the suspended field advance physical time at
unit rate. The potential may depend on physical time. -/
theorem clockGradientSuspension_clock_derivative (g : SmoothRiemannianMetric I M)
    (clock F : M → ℝ) (x : M) (hunit : normGradSqFun g clock x = 1) :
    mvfderiv I clock x (clockGradientSuspension g clock F x) = 1 := by
  have hgrad : gradFun g clock x = gradientFun g clock x := by
    unfold gradFun gradientFun mvfderiv
    rfl
  rw [normGradSqFun_def, hgrad] at hunit
  have ht : mvfderiv I clock x (gradientFun g clock x) = 1 := by
    rw [← inner_gradientFun g clock x (gradientFun g clock x)]
    exact hunit
  simp only [clockGradientSuspension, map_sub, map_smul, smul_eq_mul, ht]
  ring
end RicciFlow.Geometry
