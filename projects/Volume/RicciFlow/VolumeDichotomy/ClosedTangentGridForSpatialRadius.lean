/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSpatialCoverGrid

/-! # A separated time grid at every prescribed spatial radius -/
noncomputable section
open scoped NNReal
namespace RicciFlow.VolumeDichotomy

/-- Choose the grid before the parabolic covering. Its projected radius is at most
the requested radius and its reciprocal loses a factor of at most two. -/
theorem exists_tangent_cover_grid_for_spatial_radius
    {D R : ℝ} (hR : 0 < R) (small : 2 * R ≤ D) :
    ∃ m : ℕ, 0 < m ∧ D * (tangentCoverGridRadius m : ℝ) ≤ R ∧
      R / (2 * D) ≤ (tangentCoverGridRadius m : ℝ) := by
  let u := D / (2 * R)
  have one : 1 ≤ u := (le_div_iff₀ (by positivity)).mpr (by linarith)
  let m := ⌈u⌉₊
  have lower : u ≤ (m : ℝ) := Nat.le_ceil _
  have upper : (m : ℝ) ≤ 2 * u := (Nat.ceil_lt_add_one (zero_le_one.trans one)).le.trans
    (by linarith)
  have pos : 0 < (m : ℝ) := zero_lt_one.trans_le (one.trans lower)
  have hD : 0 < D := by linarith
  refine ⟨m,by exact_mod_cast pos,?_,?_⟩
  · change D * (1 / (2 * (m : ℝ))) ≤ R
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    have h := (div_le_iff₀ (by positivity)).mp lower
    linarith
  · change R / (2 * D) ≤ 1 / (2 * (m : ℝ))
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h : (m : ℝ) * (2 * R) ≤ 2 * D := by
      calc
        _ ≤ (2 * u) * (2 * R) := mul_le_mul_of_nonneg_right upper (by positivity)
        _ = 2 * D := by dsimp [u]; field_simp
    linarith

end RicciFlow.VolumeDichotomy
