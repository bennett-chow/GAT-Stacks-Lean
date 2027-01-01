/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.IntrinsicHessian
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling

/-!
# Algebraic coercivity of the Ricci-Hessian dissipation

These intrinsic pointwise bounds supply the coercive step in Bamler III
`Prop_improved_L2`. They need no flow equation, compactness, boundary condition
or smoothness of the scalar function whose Hessian is used.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem normSq_metric_eq_dim (g : SmoothRiemannianMetric I M) (x : M) :
    normSq0S g x 2 (metricTensor0S g x) = (Module.finrank ℝ E : ℝ) := by
  simpa only [normSq0S_eq_inner, metricTracePair0SAt] using metricTracePair0SAt_metric g x

/-- Scalar curvature squared is bounded by dimension times the Ricci square,
including dimension zero. -/
theorem scalar_sq_le_dim_mul_normSq_ricci (g : SmoothRiemannianMetric I M) (x : M) :
    (metricScalarAt g x) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * normSq0S g x 2 (metricRicciAt g x) := by
  rw [metricScalarAt_def]
  simpa only [CoordinateIdx, Fintype.card_fin] using
    metricTracePair0SAt_sq_le_card_mul_normSq0S g (coordinateFrameAtToBasis (I := I) x)
      (fun i j => inverseMetricFlatModelInChartComponent g x i j (extChartAt I x x))
      (Tensor.Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center g x)
      (metricRicciAt g x)

/-- A scale-dependent Young bound for absolute scalar curvature, valid also
in dimension zero. -/
theorem abs_scalar_le_scale_ricci_square (g : SmoothRiemannianMetric I M)
    {τ : ℝ} (hτ : 0 < τ) (x : M) :
    |metricScalarAt g x| ≤ τ / 2 * normSq0S g x 2 (metricRicciAt g x) +
      (Module.finrank ℝ E : ℝ) / (2 * τ) := by
  have hp := normSq0S_nonneg g x 2 (τ • metricRicciAt g x + metricTensor0S g x)
  have hm := normSq0S_nonneg g x 2 (τ • metricRicciAt g x - metricTensor0S g x)
  have htrace : inner0S g x 2 (metricRicciAt g x) (metricTensor0S g x) =
      metricScalarAt g x := by
    rw [inner0S_comm]
    rfl
  simp only [normSq0S_add, normSq0S_sub, normSq0S_smul,
    inner0S_smul_left, htrace, normSq_metric_eq_dim] at hp hm
  have h2τ : 0 < 2 * τ := mul_pos (by norm_num) hτ
  have he : (τ / 2 * normSq0S g x 2 (metricRicciAt g x) +
      (Module.finrank ℝ E : ℝ) / (2 * τ)) * (2 * τ) =
      τ ^ 2 * normSq0S g x 2 (metricRicciAt g x) + (Module.finrank ℝ E : ℝ) := by
    field_simp [hτ.ne']
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_right₀ h2τ).mp
    nlinarith only [hp, he]
  · apply (mul_le_mul_iff_right₀ h2τ).mp
    nlinarith only [hm, he]

/-- The negative Ricci-Hessian dissipation absorbs scalar curvature, leaving
explicit negative Hessian and Ricci squares and a dimensional scale error. -/
theorem ricci_hessian_dissipation_coercive (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) {τ : ℝ} (hτ : 0 < τ) (x : M) :
    -2 * τ * normSq0S g x 2 (metricRicciAt g x + hessTensorAt g f x -
      (1 / (2 * τ)) • metricTensor0S g x) -
      2 * τ * normSq0S g x 2 (metricRicciAt g x) + metricScalarAt g x ≤
    -(τ / 4) * normSq0S g x 2 (hessTensorAt g f x) -
      (τ / 2) * normSq0S g x 2 (metricRicciAt g x) +
      5 * (Module.finrank ℝ E : ℝ) / (8 * τ) := by
  let A := metricRicciAt g x
  let B := hessTensorAt g f x
  let C := (1 / (2 * τ)) • metricTensor0S g x
  let D := A + B - C
  have hDA : D - A = B - C := by dsimp only [D]; abel
  have hBC : B - C + C = B := sub_add_cancel B C
  have h1 := normSq0S_sub_le g x 2 D A
  rw [hDA] at h1
  have h2 := normSq0S_add_le g x 2 (B - C) C
  rw [hBC] at h2
  have hC : normSq0S g x 2 C = (Module.finrank ℝ E : ℝ) / (4 * τ ^ 2) := by
    dsimp only [C]
    rw [normSq0S_smul, normSq_metric_eq_dim]
    field_simp [hτ.ne']
    ring
  rw [hC] at h2
  have hH : normSq0S g x 2 B ≤
      4 * normSq0S g x 2 D + 4 * normSq0S g x 2 A +
        (Module.finrank ℝ E : ℝ) / (2 * τ ^ 2) := by
    have hc : 2 * ((Module.finrank ℝ E : ℝ) / (4 * τ ^ 2)) =
        (Module.finrank ℝ E : ℝ) / (2 * τ ^ 2) := by ring
    linarith only [h1, h2, hc]
  have hHt : τ / 4 * normSq0S g x 2 B ≤
      τ * normSq0S g x 2 D + τ * normSq0S g x 2 A +
        (Module.finrank ℝ E : ℝ) / (8 * τ) := by
    calc
      _ ≤ τ / 4 * (4 * normSq0S g x 2 D + 4 * normSq0S g x 2 A +
          (Module.finrank ℝ E : ℝ) / (2 * τ ^ 2)) :=
        mul_le_mul_of_nonneg_left hH (by positivity)
      _ = _ := by field_simp [hτ.ne']; ring
  have hR := (le_abs_self (metricScalarAt g x)).trans (abs_scalar_le_scale_ricci_square g hτ x)
  have hD := mul_nonneg hτ.le (normSq0S_nonneg g x 2 D)
  have hc : (Module.finrank ℝ E : ℝ) / (8 * τ) +
      (Module.finrank ℝ E : ℝ) / (2 * τ) = 5 * (Module.finrank ℝ E : ℝ) / (8 * τ) := by
    ring
  change -2 * τ * normSq0S g x 2 D - 2 * τ * normSq0S g x 2 A + metricScalarAt g x ≤
    -(τ / 4) * normSq0S g x 2 B - (τ / 2) * normSq0S g x 2 A + _
  dsimp only [A] at hHt ⊢
  linarith only [hHt, hR, hD, hc]

/-- The squared norm of the shifted Ricci-Hessian tensor is smooth for a
smooth potential and any constant metric shift. -/
theorem normSq_ricciHessian_shift_contMDiff [T2Space M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (c : ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => normSq0S g x 2
      (metricRicciAt g x + hessTensorAt g f x - c • metricTensor0S g x)) := by
  let A := metricRicci g
  let B := hessianSec (metricCov g) (metricCov_smooth g) f hf
  let C := metricTensorField g
  have hm (x : M) : metricTensorField g x = metricTensor0S g x := by
    ext v
    simp only [metricTensorField_apply, metricTensor0S_apply]
  have hh := Tensor.RSTensor.normSq0S_smooth g (A + B - c • C)
  simpa only [A, B, C, ContMDiffSection.coe_add, ContMDiffSection.coe_sub,
    ContMDiffSection.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    metricRicci_apply, hessianSec_eq_hessTensorAt, hm] using hh

end DifferentialGeometry.Geometry.Curvature
