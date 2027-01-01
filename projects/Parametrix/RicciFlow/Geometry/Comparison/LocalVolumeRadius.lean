/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.LocalJacobi

/-! # A dimension-uniform local Jacobi radius below the base injectivity bound -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
namespace RicciFlow.Geometry.Comparison

/-- This radius is chosen before any manifold or metric: only n, K and j
enter, with the proof of nonnegative curvature bound irrelevant. -/
def localVolumeRadius (n : ℕ) (K j : ℝ) (hK : 0 ≤ K) : ℝ :=
  min (Classical.choose (exists_uniform_local_jacobi_scale n (R := 1) zero_lt_one hK)) (j / 2)

/-- Positivity, unit-ball containment and the strict injectivity margin of
the same dimension-uniform radius. -/
theorem localVolumeRadius_bounds (n : ℕ) {K j : ℝ} (hK : 0 ≤ K) (hj : 0 < j) :
    0 < localVolumeRadius n K j hK ∧ localVolumeRadius n K j hK ≤ 1 ∧
      localVolumeRadius n K j hK < j := by
  have h := Classical.choose_spec (exists_uniform_local_jacobi_scale n (R := 1) zero_lt_one hK)
  exact ⟨lt_min h.1 (half_pos hj), (min_le_left _ _).trans h.2.1,
    (min_le_right _ _).trans_lt (half_lt_self hj)⟩

/-- The selected radius retains the local Jacobi error estimate at every
smaller radial norm, including the zero vector. -/
theorem localVolumeRadius_jacobi_error (n : ℕ) {K j : ℝ} (hK : 0 ≤ K)
    {s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ localVolumeRadius n K j hK) :
    gronwallBound 0 (max (Real.sqrt (n : ℝ) * K * s ^ 2) 1)
      (Real.sqrt (n : ℝ) * K * s ^ 2) 1 ≤ 1 / 4 := by
  have h := Classical.choose_spec (exists_uniform_local_jacobi_scale n (R := 1) zero_lt_one hK)
  exact h.2.2 s hs (hsr.trans (min_le_left _ _))

end RicciFlow.Geometry.Comparison
