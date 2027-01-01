/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
import Mathlib.Tactic

/-! # Public scalar metric divergence for the horizontal Bianchi row -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem bianchi_metric_scalar_covariant_derivative (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M) (v : Fin 3 → TangentSpace I x) :
    metricNabla0S g (tensor0SFieldSmulByFun ∞ φ hφ (metricTensorField g)) x v =
      mvfderiv (I := I) φ x (v 0) * g.inner x (v 1) (v 2) := by
  classical
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (v 0)
  let V : Fin 2 → ContMDiffSection I E ∞ (TangentSpace I) := fun a =>
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x (v a.succ)).choose
  have hV (a : Fin 2) : V a x = v a.succ :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x (v a.succ)).choose_spec
  have hv : Fin.cons (X x) (fun a => V a x) = v := by
    ext a
    induction a using Fin.cases with
    | zero => simpa using hX
    | succ a => simpa using hV a
  rw [metricNabla0S_apply, ← hv, totalNabla0SFun_apply_section]
  have heval := nabla0SFun_eval_smooth_slots (metricCov g) X V
    (tensor0SFieldSmulByFun ∞ φ hφ (metricTensorField g)) x
  have hmetric := nabla0SFun_eval_smooth_slots (metricCov g) X V (metricTensorField g) x
  have hz := nabla_metric_zero (metricCov g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) X x
  rw [hz] at hmetric
  have hd := DifferentialGeometry.Geometry.Operator.mvfderiv_mul (X x)
    (hφ.mdifferentiable (by simp) x)
    ((tensor0SField_eval_smooth_slots_contMDiffAt (metricTensorField g) V x).mdifferentiableAt
      (by simp))
  simp only [tensor0SField_smulByFun_apply,
    Tensor0SSpace.smul_apply, smul_eq_mul] at heval
  rw [hd] at heval
  simp only [← Finset.mul_sum] at heval
  simp only [Tensor0SSpace.zero_apply] at hmetric
  rw [heval]
  change _ = mvfderiv (I := I) φ x (X x) * g.inner x (V 0 x) (V 1 x)
  simp only [metricTensorField_apply] at hmetric ⊢
  rw [sub_eq_zero.mp hmetric.symm]
  ring

private theorem bianchi_trace_scalar_metric (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M) (tail : Fin 1 → TangentSpace I x) :
    metricTraceFirstTwo0SAt g
      (metricNabla0S g (tensor0SFieldSmulByFun ∞ φ hφ (metricTensorField g)) x) tail =
      mvfderiv (I := I) φ x (tail 0) := by
  classical
  let b := coordinateFrameAtToBasis (I := I) x
  let gInv := fun i j => inverseMetricFlatModelInChartComponent
    (I := I) g x i j (extChartAt I x x)
  have hinv := Tensor.Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center
    (I := I) g x
  rw [metricTraceFirstTwo0SAt_eq_sum_basis g b gInv hinv]
  unfold metricTrace0S2InBasis
  simp_rw [bianchi_metric_scalar_covariant_derivative]
  norm_num only [metricTraceInput_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.reduceEqDiff, ↓reduceDIte, Nat.reduceSub]
  have htail (i : Fin 1) : tail i = tail 0 := congrArg tail (Subsingleton.elim _ _)
  simp only [htail]
  calc
    _ = ∑ i, (∑ j, gInv i j * g.inner x (b j) (tail 0)) *
        mvfderiv (I := I) φ x (b i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, b.coord i (tail 0) * mvfderiv (I := I) φ x (b i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← coord_eq_sum_inverseMetric_mul_inner g x b gInv hinv]
    _ = mvfderiv (I := I) φ x (∑ i, b.coord i (tail 0) • b i) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by
      change mvfderiv (I := I) φ x (∑ i, b.repr (tail 0) i • b i) = _
      rw [b.sum_repr]

/-- Divergence of a smooth scalar multiple of the actual metric. -/
theorem bianchi_metric_scalar_divergence (g : SmoothRiemannianMetric I M)
    (φ : C^∞⟮I, M; ℝ⟯) (x : M) (V : TangentSpace I x) :
    covDiv0SField g (tensor0SFieldSmulByFun ∞ (φ : M → ℝ) φ.contMDiff
      (metricTensorField g)) x ![V] = mvfderiv I φ x V := by
  rw [covDiv0SField, metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply]
  exact bianchi_trace_scalar_metric g φ φ.contMDiff x ![V]

end RicciFlow.VolumeDichotomy
