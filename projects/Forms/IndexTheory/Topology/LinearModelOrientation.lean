import IndexTheory.Topology.ModelOrientation
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Orientation of linear maps and positive dilations -/
noncomputable section
open Manifold Module
open scoped Manifold ContDiff
open DifferentialGeometry

namespace ContinuousLinearEquiv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

/-- A linear diffeomorphism preserves the constant model orientation exactly
when its determinant is positive. -/
theorem toDiffeomorph_preservesOrientation_modelSpace_iff
    (A : E ≃L[ℝ] E) (o : Orientation ℝ E (Fin n)) (hdim : finrank ℝ E = n) :
    A.toDiffeomorph.preservesOrientation
      (ManifoldOrientation.modelSpace o hdim) (ManifoldOrientation.modelSpace o hdim) ↔
      0 < LinearMap.det A.toLinearMap := by
  have hd (x : E) :
      (A.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv =
        A.toLinearEquiv := by
    ext v
    change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) A x v = A v
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ A x v = A v
    exact congrArg (fun L : E →L[ℝ] E => L v) A.hasFDerivAt.fderiv
  have hc : Fintype.card (Fin n) = finrank ℝ E := by simp [hdim]
  constructor
  · intro h
    have h0 := h (0 : E)
    change Orientation.map (Fin n)
      (A.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (0 : E)).toLinearEquiv o = o at h0
    rw [hd] at h0
    exact (Orientation.map_eq_iff_det_pos o A.toLinearEquiv hc).mp h0
  · intro h x
    change Orientation.map (Fin n)
      (A.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv o = o
    rw [hd]
    exact (Orientation.map_eq_iff_det_pos o A.toLinearEquiv hc).mpr h

end ContinuousLinearEquiv

namespace LinearEquiv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

/-- Positive scalar dilation preserves every constant model orientation. -/
theorem smulOfNeZero_toDiffeomorph_preservesOrientation
    (o : Orientation ℝ E (Fin n)) (hdim : finrank ℝ E = n) {r : ℝ} (hr : 0 < r) :
    ((smulOfNeZero ℝ E r hr.ne').toContinuousLinearEquiv.toDiffeomorph).preservesOrientation
      (ManifoldOrientation.modelSpace o hdim) (ManifoldOrientation.modelSpace o hdim) := by
  apply (ContinuousLinearEquiv.toDiffeomorph_preservesOrientation_modelSpace_iff _ o hdim).mpr
  change 0 < LinearMap.det (r • (LinearMap.id : E →ₗ[ℝ] E))
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  exact pow_pos hr _

end LinearEquiv
