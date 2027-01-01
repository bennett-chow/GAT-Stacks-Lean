/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.EuclideanHessianConnection
import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.Euclidean
import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.CorrectionContraction
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalOrthonormalTrace
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Actual Euclidean Laplacian of the squared norm -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
namespace RicciFlow.Geometry.Operator
open DifferentialGeometry.Geometry.Operator
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The actual Levi-Civita derivative of a constant Euclidean vector field vanishes. -/
theorem euclidean_connection_const (x v w : F) :
    LeviCivita (euclideanMetric (E := F)) (fun _ : F => w) x v = 0 := by
  have hh := const_cov_eq_contr (euclideanMetric (E := F)) x x v w
  rw [chartChristoffelContraction_euclideanMetric] at hh
  exact hh

/-- The actual intrinsic Hessian of squared Euclidean norm is twice the inner product. -/
theorem euclidean_hessian_norm_sq (x v w : F) :
    hessFun (euclideanMetric (E := F)) (fun z : F => ‖z‖ ^ 2) x v w = 2 * ⟪v, w⟫_ℝ := by
  rw [hessFun_eq_fderiv_fderiv_sub_connection _ (contDiff_norm_sq ℝ) x v w,
    euclidean_connection_const]
  change fderiv ℝ (fderiv ℝ (fun z : F => ‖z‖ ^ 2)) x v w -
    fderiv ℝ (fun z : F => ‖z‖ ^ 2) x (0 : F) = _
  rw [map_zero, sub_zero, fderiv_norm_sq]
  let T : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  rw [two_smul]
  change fderiv ℝ (fun z => T z + T z) x v w = _
  have hd : HasFDerivAt (fun z => T z + T z) (T + T) x :=
    T.hasFDerivAt.add T.hasFDerivAt
  rw [hd.fderiv]
  simp only [add_apply, T, two_mul]
  rfl

/-- The true geometric Laplacian, with positive-trace convention, gives 2 dim F. -/
theorem euclidean_laplacian_norm_sq (x : F) :
    laplacian (LeviCivita (euclideanMetric (E := F))) (euclideanMetric (E := F))
      (fun z : F => ‖z‖ ^ 2) x = 2 * (Module.finrank ℝ F : ℝ) := by
  classical
  let b := stdOrthonormalBasis ℝ F
  rw [laplacian_eq_sum_hessFun_of_contMDiffOn_orthonormal _ isOpen_univ
    (contDiff_norm_sq ℝ).contMDiff.contMDiffOn (mem_univ x) b
    (fun i j => by
      change ⟪b i, b j⟫_ℝ = _
      exact b.inner_eq_ite i j)]
  simp only [euclidean_hessian_norm_sq, b.inner_eq_ite, ite_true, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end RicciFlow.Geometry.Operator
