/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.IntrinsicHessian
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Trace of the Hessian splitting defect

The pointwise trace reduction in Bamler III `eq_nabq_8nk`, for arbitrary
metric shifts and finite families of canonical differentials. No regularity
of the auxiliary family or positive tangent dimension is assumed.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

omit [T2Space M] [I.Boundaryless] in
private theorem trace_one_form_square (g : SmoothRiemannianMetric I M)
    (x : M) (α : Tensor0SSpace 1 I x) :
    metricTracePair0SAt g (α.product α) = inner0S g x 1 α α := by
  classical
  let B := coordinateFrameAtToBasis (I := I) x
  let G := fun i j => inverseMetricFlatModelInChartComponent g x i j (extChartAt I x x)
  have hG := Tensor.Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center g x
  rw [metricTracePair0SAt_eq_sum_basis g B G hG,
    inner0S_eq_coord g x 1 B G hG, coordInner0S_one_eq]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Tensor0SSpace.product_apply]
  have hl : vec2 (B i) (B j) ∘ Fin.castAdd 1 = (fun _ : Fin 1 => B i) := by
    funext l
    fin_cases l
    rfl
  have hr : vec2 (B i) (B j) ∘ Fin.natAdd 1 = (fun _ : Fin 1 => B j) := by
    funext l
    fin_cases l
    rfl
  rw [hl, hr]
  simp only [cotangentToDual_apply]
  ring

/-- The actual Hessian defect has the scalar Laplacian splitting trace,
with arbitrary auxiliary functions and every real metric shift. -/
theorem hessian_splitting_defect_trace_eq
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    {k : ℕ} (y : Fin k → M → ℝ) (c : ℝ) (x : M) :
    metricTracePair0SAt g (hessTensorAt g u x - c • (metricTensor0S g x - ∑ j : Fin k,
      (differential1FormFun (I := I) (y j) x).product
        (differential1FormFun (I := I) (y j) x))) =
      laplacian (LeviCivita g) g u x -
        c * ((Module.finrank ℝ E : ℝ) - ∑ j : Fin k, normGradSqFun g (y j) x) := by
  classical
  have hh := (scalarLap_smooth (metricCov g) (metricCov_smooth g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) u hu).eq_trace (x := x)
  change laplacian (LeviCivita g) g u x =
    metricTracePair0SAt g (hessianSec (metricCov g) (metricCov_smooth g) u hu x) at hh
  rw [hessianSec_eq_hessTensorAt] at hh
  let A := fun j : Fin k => (differential1FormFun (I := I) (y j) x).product
    (differential1FormFun (I := I) (y j) x)
  have hsum : metricTracePair0SAt g (∑ j, A j) = ∑ j, normGradSqFun g (y j) x := by
    calc
      metricTracePair0SAt g (∑ j, A j) = ∑ j, metricTracePair0SAt g (A j) := by
        change (tensor0SMetricData g x 2).flat (metricTensor0S g x) (∑ j, A j) =
          ∑ j, (tensor0SMetricData g x 2).flat (metricTensor0S g x) (A j)
        rw [map_sum]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [trace_one_form_square, inner0S_differential1FormFun_pair_eq_grad_inner]
        rfl
  rw [metricTracePair0SAt_sub, metricTracePair0SAt_smul, metricTracePair0SAt_sub,
    metricTracePair0SAt_metric, ← hh, hsum]

/-- The squared scalar splitting defect is bounded by dimension times
the intrinsic squared Hessian defect, including dimension zero. -/
theorem laplacian_splitting_defect_sq_le
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    {k : ℕ} (y : Fin k → M → ℝ) (c : ℝ) (x : M) :
    (laplacian (LeviCivita g) g u x -
      c * ((Module.finrank ℝ E : ℝ) - ∑ j : Fin k, normGradSqFun g (y j) x)) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * normSq0S g x 2
        (hessTensorAt g u x - c • (metricTensor0S g x - ∑ j : Fin k,
          (differential1FormFun (I := I) (y j) x).product
            (differential1FormFun (I := I) (y j) x))) := by
  rw [← hessian_splitting_defect_trace_eq g hu y c x]
  simpa only [CoordinateIdx, Fintype.card_fin] using
    metricTracePair0SAt_sq_le_card_mul_normSq0S g (coordinateFrameAtToBasis (I := I) x)
      (fun i j => inverseMetricFlatModelInChartComponent g x i j (extChartAt I x x))
      (Tensor.Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center g x)
      (hessTensorAt g u x - c • (metricTensor0S g x - ∑ j : Fin k,
        (differential1FormFun (I := I) (y j) x).product
          (differential1FormFun (I := I) (y j) x)))

end DifferentialGeometry.Geometry.Operator
