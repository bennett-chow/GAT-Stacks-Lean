/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.OriginalShape.MovingFrame

/-! Local matrix entries for the Chern density in arbitrary orthonormal frames. -/
noncomputable section
open Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Connection Geometry.Curvature Geometry.Operator
  Tensor0SBundle Metric.SplitCone
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] {Q : RoundSphereQuotient V₄ 3}

/-- The same polynomial in the matrices of the shape and tangential curvature operators. -/
def chernMatrixDensity (S R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (2*S.det + S.trace * R.trace/2 - (R*S).trace)/(4*Real.pi^2)

theorem chernTraceDensity_eq_matrix {T : Type*} [AddCommGroup T] [Module ℝ T]
    (b : Module.Basis (Fin 3) ℝ T) (S R : Module.End ℝ T) :
    chernTraceDensity S R = chernMatrixDensity (LinearMap.toMatrix b b S)
      (LinearMap.toMatrix b b R) := by
  unfold chernTraceDensity chernMatrixDensity
  rw [← LinearMap.det_toMatrix b,LinearMap.trace_eq_matrix_trace ℝ b,
    LinearMap.trace_eq_matrix_trace ℝ b,LinearMap.trace_eq_matrix_trace ℝ b,
    LinearMap.toMatrix_comp b b b]

/-- In each orthonormal frame, the density is a polynomial in the normalized Hessian
and smooth ambient curvature components. Principal directions need not vary continuously. -/
theorem originalChernBoundaryDensity_eq_matrix (h : SmoothRiemannianMetric (𝓡 3) Q.Q)
    (g : SmoothRiemannianMetric (𝓡 4) M) (u : M → ℝ) (j : Q.Q → M) (z : Q.Q)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) z))
    (hb : ∀ i k, h.inner z (b i) (b k) = if i = k then 1 else 0) :
    let E (i : Fin 3) := mfderiv (𝓡 3) (𝓡 4) j z (b i)
    originalChernBoundaryDensity h g u j z = chernMatrixDensity
      (fun i k => (Real.sqrt (normGradSqFun g u (j z)))⁻¹ * hessFun g u (j z) (E k) (E i))
      (fun i k => ∑ l, metricRm04StandardAt g (j z) (E l) (E k) (E i) (E l)) := by
  dsimp only
  unfold originalChernBoundaryDensity
  rw [chernTraceDensity_eq_matrix b]
  congr 1
  · ext i k
    rw [LinearMap.toMatrix_apply,angular_repr_of_orthonormal h z b hb,inner_angularShapeOperator]
    rfl
  · ext i k
    rw [LinearMap.toMatrix_apply,angular_repr_of_orthonormal h z b hb,inner_angularShapeOperator,
      angularRicciForm_eq_sum h g j z b hb]

/-- A continuous moving pair of matrices gives a continuous Chern value. -/
theorem continuous_chernMatrixDensity {P : Type*} [TopologicalSpace P]
    {A R : P → Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ i k, Continuous (fun z => A z i k))
    (hR : ∀ i k, Continuous (fun z => R z i k)) :
    Continuous (fun z => chernMatrixDensity (A z) (R z)) := by
  have hA' : Continuous A := continuous_pi fun i => continuous_pi fun k => hA i k
  have hR' : Continuous R := continuous_pi fun i => continuous_pi fun k => hR i k
  unfold chernMatrixDensity
  fun_prop

end DifferentialGeometry.FourManifold
