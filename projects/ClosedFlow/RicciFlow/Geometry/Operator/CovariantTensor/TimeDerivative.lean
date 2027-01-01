/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MetricCompatibleTimeDerivative
/-! # Subtraction for the canonical Ricci-corrected tensor time derivative -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.RSTensor
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
namespace DifferentialGeometry.PDE.RicciFlow
variable [I.Boundaryless]
/-- The canonical Ricci action on all covariant slots preserves subtraction. -/
theorem ricciTimeCorrection_sub {q : ℕ} {x : M} (g : SmoothRiemannianMetric I M)
    (A B : Tensor0SSpace q I x) :
    ricciTimeCorrection g (A - B) = ricciTimeCorrection g A - ricciTimeCorrection g B := by
  apply tensor0SSpace_ext q x
  intro slots
  simp only [ricciTimeCorrection_apply, Tensor0SSpace.sub_apply, Finset.sum_sub_distrib]

/-- Subtraction for the actual covariant time derivative, with genuine within differentiability. -/
theorem covariantTimeDerivWithin_sub {q : ℕ} {x : M}
    (g : ℝ → SmoothRiemannianMetric I M) (A B : ℝ → Tensor0SSpace q I x)
    {J : Set ℝ} {t : ℝ} (hA : DifferentiableWithinAt ℝ A J t)
    (hB : DifferentiableWithinAt ℝ B J t) :
    covariantTimeDerivWithin g (fun r => A r - B r) J t =
      covariantTimeDerivWithin g A J t - covariantTimeDerivWithin g B J t := by
  change derivWithin (A - B) J t + ricciTimeCorrection (g t) (A t - B t) = _
  have hd : derivWithin (A - B) J t = derivWithin A J t - derivWithin B J t :=
    derivWithin_sub hA hB
  rw [hd, ricciTimeCorrection_sub]
  unfold covariantTimeDerivWithin
  abel
end DifferentialGeometry.PDE.RicciFlow
