/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.GradientPairing
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Gradient-pairing length controlled by a Hessian defect

The finite differential-square tensor is evaluated before taking norms, retaining
the cancellation in Bamler III, arXiv:2009.03243v2,
`Prop_construction_almost_radial`, `eq_nabyi_nabq_naby`.
The auxiliary family is only evaluated through its pointwise differentials;
no regularity or orthonormality assumption on that family is needed.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem differential_square_apply (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) (w z : TangentSpace I x) :
    ((differential1FormFun (I := I) f x).product
      (differential1FormFun (I := I) f x)) (vec2 w z) =
        g.inner x (gradientFun g f x) w * g.inner x (gradientFun g f x) z := by
  rw [Tensor0SSpace.product_apply]
  have hleft : vec2 w z ∘ Fin.castAdd 1 = (fun _ : Fin 1 => w) := by
    funext j
    fin_cases j
    rfl
  have hright : vec2 w z ∘ Fin.natAdd 1 = (fun _ : Fin 1 => z) := by
    funext j
    fin_cases j
    rfl
  rw [hleft, hright, differential1FormFun_apply_eq_inner_gradientFun,
    differential1FormFun_apply_eq_inner_gradientFun]

private theorem metric_sub_sum_differential_square_apply {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric I M) (y : ι → M → ℝ) (x : M)
    (w z : TangentSpace I x) :
    (metricTensor0S g x - ∑ j, (differential1FormFun (I := I) (y j) x).product
      (differential1FormFun (I := I) (y j) x)) (vec2 w z) =
        g.inner x w (z - ∑ j, (g.inner x (gradientFun g (y j) x) z) •
          gradientFun g (y j) x) := by
  classical
  simp only [sub_apply, sum_apply, metricTensor0S_apply,
    map_sub, map_sum, map_smul, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [differential_square_apply g, g.symm x w]
  ring

private theorem tensor_two_apply_abs_le (g : SmoothRiemannianMetric I M)
    (x : M) (A : Tensor0SSpace 2 I x) (w z : TangentSpace I x) :
    |A (vec2 w z)| ≤ Real.sqrt (normSq0S g x 2 A) *
      (Real.sqrt (g.inner x w w) * Real.sqrt (g.inner x z z)) := by
  obtain ⟨B, hB⟩ := exists_orthonormal_basis g x
  have ht := abs_apply_le_sqrt_normSq0S g x 2 B hB A (vec2 w z)
  simpa [Fin.prod_univ_two, vec2] using ht

private theorem sqrt_le_of_le_mul_sqrt (Z C : ℝ) (hZ : 0 ≤ Z) (hC : 0 ≤ C)
    (hbound : Z ≤ C * Real.sqrt Z) : Real.sqrt Z ≤ C := by
  by_cases hz : Z = 0
  · simpa only [hz, Real.sqrt_zero] using hC
  · have hr : 0 < Real.sqrt Z :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne hZ (Ne.symm hz))
    apply (mul_le_mul_iff_right₀ hr).mp
    nlinarith only [hbound, Real.sq_sqrt hZ]

variable [T2Space M] [I.Boundaryless]

/-- The gradient-pairing length retains the exact finite Hessian defect and
the signed tangent-vector remainder, including critical points and empty families. -/
theorem sqrt_normGradSq_gradient_pairing_le_hessian_defect
    (g : SmoothRiemannianMetric I M) {u v : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    {ι : Type*} [Fintype ι] (y : ι → M → ℝ) (x : M) :
    let V := gradientFun g v x - ∑ j, (g.inner x (gradientFun g (y j) x)
      (gradientFun g v x)) • gradientFun g (y j) x
    Real.sqrt (normGradSqFun g (fun z => g.inner z (gradientFun g u z)
      (gradientFun g v z)) x) ≤
      Real.sqrt (normSq0S g x 2
        (hessTensorAt g u x - (2 : ℝ) • (metricTensor0S g x - ∑ j,
          (differential1FormFun (I := I) (y j) x).product
            (differential1FormFun (I := I) (y j) x)))) * Real.sqrt (normGradSqFun g v x) +
      Real.sqrt (normSq0S g x 2 (hessTensorAt g v x)) * Real.sqrt (normGradSqFun g u x) +
      2 * Real.sqrt (g.inner x V V) := by
  let F := fun z => g.inner z (gradientFun g u z) (gradientFun g v z)
  let W := gradientFun g F x
  let Z := normGradSqFun g F x
  let V := gradientFun g v x - ∑ j, (g.inner x (gradientFun g (y j) x)
    (gradientFun g v x)) • gradientFun g (y j) x
  let D := hessTensorAt g u x - (2 : ℝ) • (metricTensor0S g x - ∑ j,
    (differential1FormFun (I := I) (y j) x).product
      (differential1FormFun (I := I) (y j) x))
  let C := Real.sqrt (normSq0S g x 2 D) * Real.sqrt (normGradSqFun g v x) +
    Real.sqrt (normSq0S g x 2 (hessTensorAt g v x)) * Real.sqrt (normGradSqFun g u x) +
    2 * Real.sqrt (g.inner x V V)
  have hD : D (vec2 W (gradientFun g v x)) =
      hessFun g u x W (gradientFun g v x) - 2 * g.inner x W V := by
    change hessTensorAt g u x (vec2 W (gradientFun g v x)) - 2 *
      (metricTensor0S g x - ∑ j, (differential1FormFun (I := I) (y j) x).product
        (differential1FormFun (I := I) (y j) x)) (vec2 W (gradientFun g v x)) = _
    rw [hessTensorAt_apply, metric_sub_sum_differential_square_apply]
  have he : Z = D (vec2 W (gradientFun g v x)) +
      hessFun g v x W (gradientFun g u x) + 2 * g.inner x W V := by
    have hh := inner_gradient_pairing_eq_hess_apply_add g hu hv x W
    change Z = hessFun g u x W (gradientFun g v x) +
      hessFun g v x W (gradientFun g u x) at hh
    rw [hD, hh]
    ring
  have hdefect := tensor_two_apply_abs_le g x D W (gradientFun g v x)
  have hhess := tensor_two_apply_abs_le g x (hessTensorAt g v x) W (gradientFun g u x)
  rw [hessTensorAt_apply] at hhess
  have hmetric := g.abs_metric_inner_le_sqrt_metric_quadratic x W V
  have hbound : Z ≤ C * Real.sqrt Z := by
    calc
      Z ≤ |D (vec2 W (gradientFun g v x))| +
          |hessFun g v x W (gradientFun g u x)| + 2 * |g.inner x W V| := by
        rw [he]
        exact add_le_add (add_le_add (le_abs_self _) (le_abs_self _))
          (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
      _ ≤ Real.sqrt (normSq0S g x 2 D) *
          (Real.sqrt Z * Real.sqrt (normGradSqFun g v x)) +
          Real.sqrt (normSq0S g x 2 (hessTensorAt g v x)) *
          (Real.sqrt Z * Real.sqrt (normGradSqFun g u x)) +
          2 * (Real.sqrt Z * Real.sqrt (g.inner x V V)) :=
        add_le_add (add_le_add hdefect hhess)
          (mul_le_mul_of_nonneg_left hmetric (by norm_num))
      _ = _ := by dsimp only [C]; ring
  exact sqrt_le_of_le_mul_sqrt Z C (normGradSqFun_nonneg g F x) (by positivity) hbound

end DifferentialGeometry.Geometry.Operator
