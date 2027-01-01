/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Manifold
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature

/-! # The cubic and mixed terms of the four-dimensional Chern boundary density -/

noncomputable section
open Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open Geometry.Curvature Geometry.Riemannian Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The normalized Chern transgression in a principal orthonormal frame of a boundary
hypersurface in dimension four. The sign convention gives positive principal curvatures
on the boundary of the Euclidean ball. Kᵢ is the ambient sectional curvature of the
tangent plane perpendicular to the ith principal direction. -/
def chernBoundaryPolynomial (κ K : Fin 3 → ℝ) : ℝ :=
  (2 * κ 0 * κ 1 * κ 2 + ∑ i, κ i * K i) / (4 * Real.pi^2)

theorem abs_chernBoundaryPolynomial_le (κ K : Fin 3 → ℝ) {A R : ℝ}
    (hA : 0 ≤ A) (hκ : ∀ i, |κ i| ≤ A) (hK : ∀ i, |K i| ≤ R) :
    |chernBoundaryPolynomial κ K| ≤ (2*A^3+3*A*R)/(4*Real.pi^2) := by
  rw [chernBoundaryPolynomial,abs_div,abs_of_pos (by positivity : 0 < 4*Real.pi^2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (abs_add_le ..).trans
  have h₁ : |2 * κ 0 * κ 1 * κ 2| ≤ 2 * A^3 := by
    rw [show 2*A^3 = 2*A*A*A by ring]
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    gcongr <;> apply hκ
  have h₂ : |∑ i, κ i * K i| ≤ 3*A*R := by
    calc
      _ ≤ ∑ i, |κ i * K i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, A*R := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul (hκ i) (hK i) (abs_nonneg _) hA
      _ = _ := by simp; ring
  linarith

/-- Bound using the actual ambient sectional curvature in an orthonormal pair. -/
theorem abs_sectionalCurvature_le_riemannCurvatureNorm (g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) (hv : g.inner x v v = 1) (hw : g.inner x w w = 1)
    (hvw : g.inner x v w = 0) :
    |sectionalCurvature g x v w| ≤ riemannCurvatureNorm g x := by
  rw [sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal g x v w hv hw hvw,
    metricRm04StandardAt_apply]
  have hh := abs_apply_le_norm0S g x 4 (metricRm04At g x) (vec4 (I := I) (x := x) v w w v)
  have hprod : ∀ i : Fin 4, g.inner x ((vec4 (I := I) (x := x) v w w v) i)
      ((vec4 (I := I) (x := x) v w w v) i) = 1 := by
    intro i
    fin_cases i <;> simpa [vec4] using (by first | exact hv | exact hw)
  simpa only [riemannCurvatureNorm,hprod,Real.sqrt_one,Finset.prod_const_one,mul_one] using hh

/-- The bound needed on a Chern–Gauss–Bonnet boundary includes ambient curvature. -/
theorem abs_chernBoundaryDensity_le (g : SmoothRiemannianMetric I M)
    (x : M) (e : Fin 3 → TangentSpace I x) (κ : Fin 3 → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (he : ∀ i, g.inner x (e i) (e i) = 1)
    (ho : ∀ i j, i ≠ j → g.inner x (e i) (e j) = 0)
    (hκ : ∀ i, |κ i| ≤ A) :
    |chernBoundaryPolynomial κ (fun i => sectionalCurvature g x (e (i+1)) (e (i+2)))| ≤
      (2*A^3+3*A*riemannCurvatureNorm g x)/(4*Real.pi^2) := by
  apply abs_chernBoundaryPolynomial_le _ _ hA hκ
  intro i
  apply abs_sectionalCurvature_le_riemannCurvatureNorm _ _ _ _ (he _) (he _)
  exact ho _ _ (by fin_cases i <;> decide)

end DifferentialGeometry.FourManifold
