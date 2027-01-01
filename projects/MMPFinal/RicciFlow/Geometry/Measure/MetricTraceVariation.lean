/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.LinearAlgebra.MetricTrace
import DifferentialGeometry.Analysis.Integration.Measure.Family.Defs
import DifferentialGeometry.Geometry.Coordinates.Frame.Chart

/-!
# Trace variation from a symmetrized metric derivative

This is the algebraic contraction step. Its pairing derivative hypothesis
must be supplied by the actual flow derivative theorem in geometric uses.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Contracting a symmetrized pairing derivative gives twice the endomorphism trace. -/
theorem traceTimeDerivMetric_eq_two_trace_of_pairing
    (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (x : M)
    (A : TangentSpace I x →L[ℝ] TangentSpace I x)
    (hpair : ∀ v w : TangentSpace I x,
      HasDerivAt (fun s => (g s).inner x v w)
        ((g t).inner x (A v) w + (g t).inner x v (A w)) t) :
    traceTimeDerivMetric (I := I) g t x =
      2 * LinearMap.trace ℝ (TangentSpace I x) A.toLinearMap := by
  let hx := mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x
  let e := chartBasisFamily (I := I) x hx
  let B := ContinuousLinearMap.toLinearMap₁₂ ((g t).inner x)
  have hG : Matrix.of (fun i j => B (e i) (e j)) = chartGramMatrix (g t) x x := by
    ext i j
    simp only [B, e, chartBasisFamily_apply]
    rfl
  have hunit : IsUnit (Matrix.of (fun i j => B (e i) (e j))).det := by
    rw [hG]
    exact isUnit_iff_ne_zero.mpr (ne_of_gt (chartGramMatrix_det_pos (g t) x hx))
  have hD : Matrix.of (fun i j =>
      deriv (fun s => chartGramMatrix (g s) x x i j) t) =
      Matrix.of (fun i j => B (A (e i)) (e j) + B (e i) (A (e j))) := by
    ext i j
    simpa only [Matrix.of_apply, B, e, chartBasisFamily_apply, chartGramMatrix_apply,
      ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] using
      (hpair (chartBasisVecFiber x i x) (chartBasisVecFiber x j x)).deriv
  rw [traceTimeDerivMetric, hD, ← hG]
  exact LinearMap.trace_gram_inv_mul_symmetrized B e A.toLinearMap hunit
end DifferentialGeometry.Integral.Measure

