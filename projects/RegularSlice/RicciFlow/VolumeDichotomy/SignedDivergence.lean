/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
import Mathlib.Tactic

/-! # Divergence of the full signed Ricci tensor

Source: `VolumeDichotomy02.tex`, equation `eq:signed-projection` and its following
paragraph. This file concerns the FULL covariant tensor `(S/2)g - Ric`.
The projected curvature operator E is a different object. Bounds for derivatives
of the projection, radial errors, and eigenline estimates remain open.
-/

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

private def scalarMetricTensor (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :=
  tensor0SFieldSmulByFun ∞ φ hφ (metricTensorField g)

private theorem nabla_scalarMetric_eval (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M) (v : Fin 3 → TangentSpace I x) :
    metricNabla0S g (scalarMetricTensor g φ hφ) x v =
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
    (scalarMetricTensor g φ hφ) x
  have hmetric := nabla0SFun_eval_smooth_slots (metricCov g) X V (metricTensorField g) x
  have hz := nabla_metric_zero (metricCov g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) X x
  rw [hz] at hmetric
  have hd := DifferentialGeometry.Geometry.Operator.mvfderiv_mul (X x)
    (hφ.mdifferentiable (by simp) x)
    ((tensor0SField_eval_smooth_slots_contMDiffAt (metricTensorField g) V x).mdifferentiableAt
      (by simp))
  simp only [scalarMetricTensor, tensor0SField_smulByFun_apply,
    Tensor0SSpace.smul_apply, smul_eq_mul] at heval
  rw [hd] at heval
  simp only [← Finset.mul_sum] at heval
  simp only [Tensor0SSpace.zero_apply] at hmetric
  unfold scalarMetricTensor
  rw [heval]
  change _ = mvfderiv (I := I) φ x (X x) * g.inner x (V 0 x) (V 1 x)
  simp only [metricTensorField_apply] at hmetric ⊢
  rw [sub_eq_zero.mp hmetric.symm]
  ring

private theorem trace_nabla_scalarMetric (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M) (tail : Fin 1 → TangentSpace I x) :
    metricTraceFirstTwo0SAt g (metricNabla0S g (scalarMetricTensor g φ hφ) x) tail =
      mvfderiv (I := I) φ x (tail 0) := by
  classical
  let b := coordinateFrameAtToBasis (I := I) x
  let gInv := fun i j => inverseMetricFlatModelInChartComponent
    (I := I) g x i j (extChartAt I x x)
  have hinv := Tensor.Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center
    (I := I) g x
  rw [metricTraceFirstTwo0SAt_eq_sum_basis g b gInv hinv]
  unfold metricTrace0S2InBasis
  simp_rw [nabla_scalarMetric_eval]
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

/-- The full signed covariant tensor from the Bianchi argument, with no
projection onto the orthogonal complement of the potential gradient. -/
def negativeEinsteinTensor (g : SmoothRiemannianMetric I M) :=
  (1 / 2 : ℝ) • scalarMetricTensor g (metricScalarAt g) (metricScalar_smooth g) - metricRicci g

/-- Evaluation identifies the tensor with precisely `(S/2)g - Ric`. -/
@[simp] theorem negativeEinsteinTensor_apply (g : SmoothRiemannianMetric I M)
    (x : M) (v : Fin 2 → TangentSpace I x) :
    negativeEinsteinTensor g x v =
      (metricScalarAt g x / 2) * g.inner x (v 0) (v 1) - metricRicci g x v := by
  simp only [negativeEinsteinTensor, scalarMetricTensor, ContMDiffSection.coe_sub,
    Pi.sub_apply, ContMDiffSection.coe_smul, Pi.smul_apply, tensor0SField_smulByFun_apply,
    Tensor0SSpace.sub_apply, Tensor0SSpace.smul_apply, metricTensorField_apply, smul_eq_mul]
  ring

/-- Intrinsic divergence of the FULL `(S/2)g - Ric` tensor vanishes. This
uses metric compatibility and contracted Bianchi, without any shrinker input. -/
theorem negativeEinsteinTensor_divergence (g : SmoothRiemannianMetric I M) :
    covDiv0SField g (negativeEinsteinTensor g) = 0 := by
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext 1 x
  intro tail
  simp only [covDiv0SField, metricTraceFirstTwoField_apply,
    ContMDiffSection.coe_zero, Pi.zero_apply, Tensor0SSpace.zero_apply]
  rw [metricTraceFirstTwo0STensor_apply]
  unfold negativeEinsteinTensor
  rw [metricNabla0S_sub, metricNabla0S_smul]
  change metricTraceFirstTwo0SAt g
    ((1 / 2 : ℝ) • (metricNabla0S g
      (scalarMetricTensor g (metricScalarAt g) (metricScalar_smooth g)) x) -
      metricNabla0S g (metricRicci g) x) tail = 0
  rw [metricTraceFirstTwo0SAt_sub, metricTraceFirstTwo0SAt_smul,
    trace_nabla_scalarMetric]
  have hb := metricRicci_divergence g x (tail 0)
  have htail : (fun _ : Fin 1 => tail 0) = tail := by ext i; fin_cases i; rfl
  rw [htail] at hb
  change (1 / 2 : ℝ) * mvfderiv (I := I) (metricScalarAt g) x (tail 0) -
    metricTraceFirstTwo0SAt g (metricNablaRic g x) tail = 0
  rw [hb]
  rw [← htail]
  simp [differential1FormFun]

end RicciFlow.VolumeDichotomy
