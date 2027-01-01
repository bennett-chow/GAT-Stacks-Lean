/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.GradientPairing
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Gradient of a scalar energy defect

The pointwise gradient reduction in Bamler III `eq_nabq2_4q_small_proof`,
retaining the exact Hessian defect before taking norms. The metric shift is
an arbitrary real number and the auxiliary functions need not be smooth.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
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
        g.inner x w (gradientFun g f x) * g.inner x z (gradientFun g f x) := by
  rw [Tensor0SSpace.product_apply]
  have hl : vec2 w z ∘ Fin.castAdd 1 = (fun _ : Fin 1 => w) := by
    funext j
    fin_cases j
    rfl
  have hr : vec2 w z ∘ Fin.natAdd 1 = (fun _ : Fin 1 => z) := by
    funext j
    fin_cases j
    rfl
  rw [hl, hr, differential1FormFun_apply_eq_inner_gradientFun,
    differential1FormFun_apply_eq_inner_gradientFun,
    g.symm x (gradientFun g f x) w, g.symm x (gradientFun g f x) z]

variable [T2Space M] [I.Boundaryless]

/-- The gradient of the scalar energy defect is bounded by its actual Hessian
splitting defect and coordinate pairings, for arbitrary signed metric shifts. -/
theorem sqrt_normGradSq_gradient_energy_sub_le_hessian_defect
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    {ι : Type*} [Fintype ι] (y : ι → M → ℝ) (c : ℝ) (x : M) :
    Real.sqrt (normGradSqFun g (fun z => normGradSqFun g u z - 2 * c * u z) x) ≤
      2 * Real.sqrt (normSq0S g x 2
        (hessTensorAt g u x - c • (metricTensor0S g x - ∑ j,
          (differential1FormFun (I := I) (y j) x).product
            (differential1FormFun (I := I) (y j) x)))) * Real.sqrt (normGradSqFun g u x) +
      2 * |c| * ∑ j, |g.inner x (gradientFun g u x) (gradientFun g (y j) x)| *
        Real.sqrt (normGradSqFun g (y j) x) := by
  classical
  let F := fun z => normGradSqFun g u z - 2 * c * u z
  let U := gradientFun g u x
  let Y := fun j => gradientFun g (y j) x
  let D := hessTensorAt g u x - c • (metricTensor0S g x - ∑ j,
    (differential1FormFun (I := I) (y j) x).product
      (differential1FormFun (I := I) (y j) x))
  let C := 2 * Real.sqrt (normSq0S g x 2 D) * Real.sqrt (normGradSqFun g u x) +
    2 * |c| * ∑ j, |g.inner x U (Y j)| * Real.sqrt (normGradSqFun g (y j) x)
  change Real.sqrt (normGradSqFun g F x) ≤ C
  apply grad_norm_le_of_mvfderiv_bound g (by dsimp only [C]; positivity)
  intro w
  have hu' := hu.mdifferentiable (by simp) x
  have hQ := (normGradSqFun_contMDiff g hu).mdifferentiable (by simp) x
  have hgrad : gradientFun g F x =
      gradientFun g (normGradSqFun g u) x - (2 * c) • U := by
    have hc : MDifferentiableAt I 𝓘(ℝ) (fun z => 2 * c * u z) x :=
      (contMDiff_const.mul hu).mdifferentiable (by simp) x
    dsimp only [F]
    rw [gradientFun_sub g hQ hc]
    rw [show (fun z => 2 * c * u z) = (2 * c) • u from rfl,
      gradientFun_const_smul g (2 * c) hu']
  have hh := inner_gradient_pairing_eq_hess_apply_add g hu hu x w
  change g.inner x (gradientFun g (normGradSqFun g u) x) w =
    hessFun g u x w U + hessFun g u x w U at hh
  have hd : g.inner x (gradientFun g F x) w =
      2 * hessFun g u x w U - 2 * c * g.inner x U w := by
    rw [hgrad]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [hh]
    ring
  have hD : D (vec2 w U) = hessFun g u x w U -
      c * (g.inner x w U - ∑ j, g.inner x U (Y j) * g.inner x w (Y j)) := by
    dsimp only [D]
    simp only [sub_apply, smul_apply, smul_eq_mul, sum_apply,
      hessTensorAt_apply, metricTensor0S_apply, differential_square_apply g]
    congr 2
    change g.inner x w U - _ = g.inner x w U - _
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have he : mvfderiv (I := I) F x w = 2 * D (vec2 w U) -
      2 * c * ∑ j, g.inner x U (Y j) * g.inner x w (Y j) := by
    rw [← inner_gradientFun g F x w, hd, hD, g.symm x U w]
    ring
  obtain ⟨B, hB⟩ := exists_orthonormal_basis g x
  have hdefect : |D (vec2 w U)| ≤ Real.sqrt (normSq0S g x 2 D) *
      (Real.sqrt (g.inner x w w) * Real.sqrt (normGradSqFun g u x)) := by
    have ht : |D (vec2 w U)| ≤ Real.sqrt (normSq0S g x 2 D) *
        (Real.sqrt (g.inner x w w) * Real.sqrt (g.inner x U U)) := by
      simpa [Fin.prod_univ_two, vec2] using
        abs_apply_le_sqrt_normSq0S g x 2 B hB D (vec2 w U)
    exact ht
  have hsum : |∑ j, g.inner x U (Y j) * g.inner x w (Y j)| ≤
      (∑ j, |g.inner x U (Y j)| * Real.sqrt (normGradSqFun g (y j) x)) *
        Real.sqrt (g.inner x w w) := by
    calc
      _ ≤ ∑ j, |g.inner x U (Y j) * g.inner x w (Y j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |g.inner x U (Y j)| *
          (Real.sqrt (g.inner x w w) * Real.sqrt (normGradSqFun g (y j) x)) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (g.abs_metric_inner_le_sqrt_metric_quadratic x w (Y j)) (abs_nonneg _)
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
  calc
    |mvfderiv (I := I) F x w| ≤
        2 * |D (vec2 w U)| + 2 * |c| *
          |∑ j, g.inner x U (Y j) * g.inner x w (Y j)| := by
      rw [he]
      simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc] using
        abs_sub (2 * D (vec2 w U))
          (2 * c * ∑ j, g.inner x U (Y j) * g.inner x w (Y j))
    _ ≤ 2 * (Real.sqrt (normSq0S g x 2 D) *
        (Real.sqrt (g.inner x w w) * Real.sqrt (normGradSqFun g u x))) +
        2 * |c| * ((∑ j, |g.inner x U (Y j)| *
          Real.sqrt (normGradSqFun g (y j) x)) * Real.sqrt (g.inner x w w)) :=
      add_le_add (mul_le_mul_of_nonneg_left hdefect (by norm_num))
        (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = C * Real.sqrt (g.inner x w w) := by dsimp only [C]; ring

end DifferentialGeometry.Geometry.Operator
