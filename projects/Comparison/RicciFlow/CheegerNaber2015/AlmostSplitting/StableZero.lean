/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Topology.FixedPoint.Brouwer
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Stability of a specified value on a transverse disk

A continuous map from a Euclidean disk close to its affine parametrization
covers the smaller concentric disk. This applies to the actual original
tuples in local charts even when only uniform convergence is available.
-/

noncomputable section

open Set Metric

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous map from the unit parameter disk which tracks the affine
map z ↦ b + r z to within η attains every target within r−η of the center. -/
theorem closedBall_subset_range_of_disk_close_affine
    (b : E) {r η : ℝ} (hr : 0 < r) (f : closedBall (0 : E) 1 → E)
    (hf : Continuous f) (he : ∀ z, dist (f z) (b + r • z.val) ≤ η) :
    closedBall b (r - η) ⊆ range f := by
  intro y hy
  let W (z : closedBall (0 : E) 1) := r⁻¹ • (y - f z) + z.val
  have hW (z : closedBall (0 : E) 1) : W z ∈ closedBall (0 : E) 1 := by
    have hscaled : r • W z = (y - b) + ((b + r • z.val) - f z) := by
      dsimp only [W]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
    have hnorm : ‖r • W z‖ ≤ r := by
      rw [hscaled]
      apply (norm_add_le _ _).trans
      have hy' : ‖y - b‖ ≤ r - η := by simpa only [mem_closedBall, dist_eq_norm] using hy
      have he' := he z
      rw [dist_comm, dist_eq_norm] at he'
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hnorm
    rw [mem_closedBall, dist_zero_right]
    exact (mul_le_mul_iff_right₀ hr).mp (hnorm.trans_eq (mul_one r).symm)
  let T (z : closedBall (0 : E) 1) : closedBall (0 : E) 1 := ⟨W z, hW z⟩
  have hT : Continuous T := by
    apply Continuous.subtype_mk
    exact ((continuous_const.sub hf).const_smul r⁻¹).add continuous_subtype_val
  obtain ⟨z, hz⟩ := Topology.FixedPoint.exists_fixedPoint_closedBall_of_continuous T hT
  have heq : r⁻¹ • (y - f z) + z.val = z.val := congrArg Subtype.val hz
  have hz0 : r⁻¹ • (y - f z) = 0 := add_right_cancel (heq.trans (zero_add z.val).symm)
  exact ⟨z, (sub_eq_zero.mp ((smul_eq_zero.mp hz0).resolve_left (inv_ne_zero hr.ne'))).symm⟩

/-- An actual continuous disk in a source chart which approximates a horizontal
disk in limiting product coordinates contains an exact zero of the source tuple. -/
theorem exists_zero_in_disk_of_coordinate_approximation {X : Type*}
    (u : X → E) (c : closedBall (0 : E) 1 → X) {r : ℝ} (hr : 0 < r)
    (hc : Continuous (u ∘ c)) (he : ∀ z, dist (u (c z)) (r • z.val) ≤ r) :
    ∃ x ∈ range c, u x = 0 := by
  obtain ⟨z, hz⟩ := closedBall_subset_range_of_disk_close_affine 0 hr (u ∘ c) hc
    (fun z => by simpa using he z) (show (0 : E) ∈ closedBall 0 (r - r) by simp)
  exact ⟨c z, mem_range_self z, hz⟩

end DifferentialGeometry
