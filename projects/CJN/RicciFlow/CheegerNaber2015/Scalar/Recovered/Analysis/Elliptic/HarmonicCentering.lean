/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! Centering local smooth functions preserves their actual energy and Laplacian. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Subtracting any constant on an open smooth domain preserves both the
actual squared gradient and the actual Levi-Civita Laplacian pointwise. -/
theorem contMDiffOn_centered_energy_laplacian
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U) (c : ℝ) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => u x - c) U ∧
      ∀ x ∈ U, normGradSqFun g (fun y => u y - c) x = normGradSqFun g u x ∧
        laplacian (LeviCivita g) g (fun y => u y - c) x =
          laplacian (LeviCivita g) g u x := by
  refine ⟨hu.sub contMDiffOn_const, ?_⟩
  intro x hx
  have hux : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ u x := (hu x hx).contMDiffAt (hU.mem_nhds hx)
  have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) u y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ((hu y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hgrad := Geometry.Connection.gradFun_sub g
    (hux.mdifferentiableAt (by simp)) (mdifferentiableAt_const (c := c))
  rw [Geometry.Connection.gradFun_const, sub_zero] at hgrad
  refine ⟨?_, ?_⟩
  · simp only [normGradSqFun_def, hgrad]
  · have heq : (fun y => u y - c) = fun y => -c + u y := by
      funext y
      ring
    rw [heq]
    exact laplacian_add_const (LeviCivita g) g (-c) hnear
      ((gradientFun_contMDiffAt g hux).mdifferentiableAt (by simp))
end DifferentialGeometry
