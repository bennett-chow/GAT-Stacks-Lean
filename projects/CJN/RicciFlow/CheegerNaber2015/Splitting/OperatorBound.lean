/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Splitting.Component
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean directional derivative bound for componentwise splitting

The Euclidean target norm has an explicit rank factor when the available
pointwise estimates are given on the individual coordinates.
-/

noncomputable section
open Manifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The differential in each direction, bundled with the Euclidean target norm,
has the bound obtained by summing the squared component inequalities. -/
theorem IsComponentSplittingOnBall.norm_differential_le
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {o : M} {r ε : ℝ} (h : IsComponentSplittingOnBall g u o r ε)
    {x : M} (hx : x ∈ riemannianBallOf g o r) (w : TangentSpace I x) :
    ‖WithLp.toLp 2 (fun a => mvfderiv I (u a) x w)‖ ≤
      Real.sqrt k * ((1 + ε) * Real.sqrt (g.inner x w w)) := by
  let L := (1 + ε) * Real.sqrt (g.inner x w w)
  have hL : 0 ≤ L := mul_nonneg (by linarith [h.tolerance_pos]) (Real.sqrt_nonneg _)
  have hbound (a : Fin k) : |mvfderiv I (u a) x w| ≤ L := by
    have hd : mvfderiv I (u a) x w = g.inner x (gradFun g (u a) x) w :=
      (inner_gradFun g (u a) x w).symm
    rw [hd]
    exact (g.abs_metric_inner_le_sqrt_metric_quadratic x _ w).trans
      (mul_le_mul_of_nonneg_right (h.gradient a x hx) (Real.sqrt_nonneg _))
  have hs : (∑ a, |mvfderiv I (u a) x w| ^ 2) ≤ (k : ℝ) * L ^ 2 := by
    calc
      _ ≤ ∑ _a : Fin k, L ^ 2 :=
        Finset.sum_le_sum fun a _ => (sq_le_sq₀ (abs_nonneg _) hL).mpr (hbound a)
      _ = _ := by simp
  rw [EuclideanSpace.norm_eq]
  calc
    _ ≤ Real.sqrt ((k : ℝ) * L ^ 2) := Real.sqrt_le_sqrt hs
    _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq hL]

end DifferentialGeometry
