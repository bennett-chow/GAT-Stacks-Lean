/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.TensorSquare
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
/-! # Metric shifts and covariance of actual tensor squares -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
namespace RicciFlow.Geometry.Metric
omit [T2Space M] [FiniteDimensional ℝ E] in
/-- Orthonormal metric contraction reconstructs the first slot of any covariant two-tensor. -/
theorem tensor_first_slot_basis_sum {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (B : Module.Basis Idx ℝ (TangentSpace I x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
    (A : Tensor0SSpace 2 I x) (v w : TangentSpace I x) :
    (∑ i, g.inner x (B i) v * A (vec2 (B i) w)) = A (vec2 v w) := by
  let L := (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x A).toContinuousLinearMap
    (vec2 0 w) 0
  have hL (z : TangentSpace I x) : L z = A (vec2 z w) := by
    change A (Function.update (vec2 0 w) 0 z) = A (vec2 z w)
    congr 1
    ext j
    fin_cases j <;> simp [vec2]
  have hb : (∑ i, g.inner x (B i) v • B i) = v := by
    simp_rw [g.symm x (B _) v, ← basis_repr_eq_inner_of_orthonormal g B hB]
    exact B.sum_repr v
  calc
    (∑ i, g.inner x (B i) v * A (vec2 (B i) w)) =
        L (∑ i, g.inner x (B i) v • B i) := by
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      simp only [hL]
    _ = A (vec2 v w) := by rw [hb,hL]

omit [T2Space M] in
/-- Exact square expansion after a metric shift, retaining both cross terms for nonsymmetric
inputs. -/
theorem tensorSquare_add_metric_apply (g : SmoothRiemannianMetric I M) {x : M}
    (A : Tensor0SSpace 2 I x) (c : ℝ) (v w : TangentSpace I x) :
    tensorSquare g (A + c • metricTensorField g x) (vec2 v w) =
      tensorSquare g A (vec2 v w) + c*(A (vec2 v w) + A (vec2 w v)) +
        c^2 * g.inner x v w := by
  obtain ⟨B,hB⟩ := exists_orthonormal_basis g x
  rw [tensorSquare_apply g B hB, tensorSquare_apply g B hB]
  simp only [Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply, smul_eq_mul,
    metricTensorField_apply, vec2, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  have hc := tensor_first_slot_basis_sum g B hB A v w
  have hd := tensor_first_slot_basis_sum g B hB A w v
  have hm := tensor_first_slot_basis_sum g B hB (metricTensorField g x) v w
  simp only [metricTensorField_apply, vec2, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hm
  calc
    _ = (∑ i, A (vec2 (B i) v) * A (vec2 (B i) w)) +
        c * (∑ i, g.inner x (B i) v * A (vec2 (B i) w)) +
        c * (∑ i, g.inner x (B i) w * A (vec2 (B i) v)) +
        c^2 * (∑ i, g.inner x (B i) v * g.inner x (B i) w) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hc,hd,hm]; ring
end RicciFlow.Geometry.Metric
namespace RicciFlow.Geometry.Metric
omit [T2Space M] in
private theorem square_sub_expansion {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (e : Module.Basis Idx ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (A B : Tensor0SSpace 2 I x) (v w : TangentSpace I x) :
    tensorSquare g (A-B) (vec2 v w) = tensorSquare g A (vec2 v w) -
      (∑ i, A (vec2 (e i) v) * B (vec2 (e i) w)) -
      (∑ i, B (vec2 (e i) v) * A (vec2 (e i) w)) + tensorSquare g B (vec2 v w) := by
  rw [tensorSquare_apply g e he, tensorSquare_apply g e he, tensorSquare_apply g e he]
  simp only [Tensor0SSpace.sub_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [T2Space M] in
/-- Subtracting a fixed tensor preserves square integrability when the linear entries are
integrable. -/
theorem integrable_tensorSquare_sub {N : Type*} [MeasurableSpace N]
    (μ : Measure N) [IsFiniteMeasure μ] (g : SmoothRiemannianMetric I M) {x : M}
    (A : N → Tensor0SSpace 2 I x) (B : Tensor0SSpace 2 I x)
    (hA : ∀ v w, Integrable (fun y => A y (vec2 v w)) μ)
    (v w : TangentSpace I x) (hQ : Integrable (fun y => tensorSquare g (A y) (vec2 v w)) μ) :
    Integrable (fun y => tensorSquare g (A y - B) (vec2 v w)) μ := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis g x
  have hX : Integrable (fun y => ∑ i, A y (vec2 (e i) v) * B (vec2 (e i) w)) μ :=
    integrable_finsetSum _ fun i _ => (hA (e i) v).mul_const _
  have hY : Integrable (fun y => ∑ i, B (vec2 (e i) v) * A y (vec2 (e i) w)) μ :=
    integrable_finsetSum _ fun i _ => (hA (e i) w).const_mul _
  have hh := ((hQ.sub hX).sub hY).add (integrable_const (tensorSquare g B (vec2 v w)))
  exact hh.congr (Filter.Eventually.of_forall fun y =>
    (square_sub_expansion g e he (A y) B v w).symm)

omit [T2Space M] in
/-- The actual tensor covariance identity under a probability measure; no commutation is assumed. -/
theorem integral_tensorSquare_sub_mean {N : Type*} [MeasurableSpace N]
    (μ : Measure N) [IsProbabilityMeasure μ] (g : SmoothRiemannianMetric I M) {x : M}
    (A : N → Tensor0SSpace 2 I x) (B : Tensor0SSpace 2 I x)
    (hA : ∀ v w, Integrable (fun y => A y (vec2 v w)) μ)
    (hmean : ∀ v w, (∫ y, A y (vec2 v w) ∂μ) = B (vec2 v w))
    (v w : TangentSpace I x) (hQ : Integrable (fun y => tensorSquare g (A y) (vec2 v w)) μ) :
    (∫ y, tensorSquare g (A y - B) (vec2 v w) ∂μ) =
      (∫ y, tensorSquare g (A y) (vec2 v w) ∂μ) - tensorSquare g B (vec2 v w) := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis g x
  have hX : Integrable (fun y => ∑ i, A y (vec2 (e i) v) * B (vec2 (e i) w)) μ :=
    integrable_finsetSum _ fun i _ => (hA (e i) v).mul_const _
  have hY : Integrable (fun y => ∑ i, B (vec2 (e i) v) * A y (vec2 (e i) w)) μ :=
    integrable_finsetSum _ fun i _ => (hA (e i) w).const_mul _
  have hU : Integrable (fun y => tensorSquare g (A y) (vec2 v w) -
      ∑ i, A y (vec2 (e i) v) * B (vec2 (e i) w)) μ := hQ.sub hX
  have hV : Integrable (fun y => tensorSquare g (A y) (vec2 v w) -
      (∑ i, A y (vec2 (e i) v) * B (vec2 (e i) w)) -
      (∑ i, B (vec2 (e i) v) * A y (vec2 (e i) w))) μ := hU.sub hY
  simp_rw [square_sub_expansion g e he]
  rw [integral_add hV (integrable_const _),
    integral_sub hU hY, integral_sub hQ hX,
    integral_finsetSum _ (fun i _ => (hA (e i) v).mul_const _),
    integral_finsetSum _ (fun i _ => (hA (e i) w).const_mul _)]
  simp only [integral_mul_const, integral_const_mul, hmean, integral_const,
    probReal_univ, one_smul]
  rw [← tensorSquare_apply g e he]
  ring
end RicciFlow.Geometry.Metric
