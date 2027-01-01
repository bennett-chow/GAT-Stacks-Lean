/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HessianMetricComparison
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! # Hessian control from the actual connection difference -/
set_option autoImplicit false
noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [I.Boundaryless] [T2Space M]

/-- One-sided metric comparison and an actual connection-difference bound
transport a two-sided Hessian estimate for the same smooth function. -/
theorem abs_hessian_le_of_connection_difference
    (g₀ g : SmoothRiemannianMetric I M) {Λ G H A : ℝ}
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hmetric : ∀ (x : M) (v : TangentSpace I x), g₀.inner x v v ≤ Λ * g.inner x v v)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hgrad : ∀ x, Real.sqrt (g₀.inner x (gradientFun g₀ f x) (gradientFun g₀ f x)) ≤ G)
    (hhess : ∀ (x : M) (v : TangentSpace I x), |hessFun g₀ f x v v| ≤ H * g₀.inner x v v)
    (hconn : ∀ (x : M) (v : TangentSpace I x),
      Real.sqrt (g₀.inner x
        (CovariantDerivative.difference (LeviCivita g) (LeviCivita g₀) x v v)
        (CovariantDerivative.difference (LeviCivita g) (LeviCivita g₀) x v v)) ≤
        A * g₀.inner x v v)
    (x : M) (v : TangentSpace I x) :
    |hessFun g f x v v| ≤ ((H + G * A) * Λ) * g.inner x v v := by
  let z := CovariantDerivative.difference (LeviCivita g) (LeviCivita g₀) x v v
  have hd : |mvfderiv I f x z| ≤ G * (A * g₀.inner x v v) := by
    rw [← inner_gradientFun g₀ f x z]
    exact (SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g₀ x _ z).trans
      (mul_le_mul (hgrad x) (hconn x v) (Real.sqrt_nonneg _) hG)
  have he := hessFun_sub_eq_neg_mvfderiv_connectionDifference g g₀ isOpen_univ
    hf.contMDiffOn (mem_univ x) v v
  have he' : hessFun g f x v v = hessFun g₀ f x v v - mvfderiv I f x z := by
    change hessFun g f x v v - hessFun g₀ f x v v = -mvfderiv I f x z at he
    linarith
  rw [he']
  calc
    _ ≤ |hessFun g₀ f x v v| + |mvfderiv I f x z| := abs_sub _ _
    _ ≤ H * g₀.inner x v v + G * (A * g₀.inner x v v) := add_le_add (hhess x v) hd
    _ = (H + G * A) * g₀.inner x v v := by ring
    _ ≤ (H + G * A) * (Λ * g.inner x v v) :=
      mul_le_mul_of_nonneg_left (hmetric x v) (by positivity)
    _ = _ := by ring

end RicciFlow.Geometry.Operator
