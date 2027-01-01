/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedNormalRadial

/-! # Trace-square of the derivative of a local unit axial field

The lower block need not be symmetric. This is the trace-square occurring
in the local Yano identity, rather than the Hilbert--Schmidt norm-square.
-/
noncomputable section
open Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators Matrix
namespace RicciFlow.VolumeDichotomy

/-- An endomorphism taking values in the complement of its first axis has
trace-square equal to the trace-square of its lower compression. -/
theorem trace_square_eq_lower_block {d : ℕ}
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hrow : ∀ j, A 0 j = 0) :
    Matrix.trace (A*A) =
      Matrix.trace (A.submatrix Fin.succ Fin.succ * A.submatrix Fin.succ Fin.succ) := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ, hrow]

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Matrix of the genuine ambient derivative in a frame. Column j is ∇_{e_j}n. -/
def axialDerivativeMatrix (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) (x : M) {d : ℕ}
    (e : Fin d → TangentSpace I x) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => g.inner x (metricCov g (fun y => n y) x (e j)) (e i)

omit [T2Space M] in
/-- Unit normalization removes the row along n. Thus the longitudinal
acceleration column contributes nothing to tr((∇n)²). -/
theorem unit_axial_derivative_trace_square
    (g : SmoothRiemannianMetric I M) (n : SmoothTangentField (I := I) (M := M))
    (x : M) {d : ℕ} (e : Fin (d + 1) → TangentSpace I x) (he : e 0 = n x)
    (hunit : (fun y => g.inner y (n y) (n y)) =ᶠ[𝓝 x] fun _ => 1) :
    Matrix.trace (axialDerivativeMatrix g n x e * axialDerivativeMatrix g n x e) =
      Matrix.trace ((axialDerivativeMatrix g n x e).submatrix Fin.succ Fin.succ *
        (axialDerivativeMatrix g n x e).submatrix Fin.succ Fin.succ) := by
  apply trace_square_eq_lower_block
  intro j
  change g.inner x (metricCov g (fun y => n y) x (e j)) (e 0) = 0
  rw [he]
  exact orthogonal_unit_derivative g n hunit (e j)

end RicciFlow.VolumeDichotomy
