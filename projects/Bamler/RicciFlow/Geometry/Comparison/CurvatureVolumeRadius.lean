/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.LocalJacobi

/-! # A universal normal-coordinate radius for unit curvature control

The radius is selected before the metric or manifold. It retains the Jacobi
error needed by the local Cheeger--Gromov--Taylor estimate.
-/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
namespace RicciFlow.Geometry.Comparison

/-- A dimensional radius, with no dependence on a metric or curvature cap
outside the unit ball. -/
def curvatureVolumeRadius (n : ℕ) : ℝ :=
  min (Classical.choose (exists_uniform_local_jacobi_scale n
    (R := 1) (K := 1) zero_lt_one zero_le_one)) Real.pi

theorem curvatureVolumeRadius_bounds (n : ℕ) :
    0 < curvatureVolumeRadius n ∧ curvatureVolumeRadius n ≤ 1 ∧
      curvatureVolumeRadius n ≤ Real.pi := by
  have h := Classical.choose_spec (exists_uniform_local_jacobi_scale n
    (R := 1) (K := 1) zero_lt_one zero_le_one)
  exact ⟨lt_min h.1 Real.pi_pos, (min_le_left _ _).trans h.2.1, min_le_right _ _⟩

theorem curvatureVolumeRadius_jacobi_error (n : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (har : a ≤ curvatureVolumeRadius n) :
    gronwallBound 0 (max (Real.sqrt (n : ℝ) * 1 * a ^ 2) 1)
      (Real.sqrt (n : ℝ) * 1 * a ^ 2) 1 ≤ 1 / 4 := by
  have h := Classical.choose_spec (exists_uniform_local_jacobi_scale n
    (R := 1) (K := 1) zero_lt_one zero_le_one)
  exact h.2.2 a ha (har.trans (min_le_left _ _))

end RicciFlow.Geometry.Comparison
