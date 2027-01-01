/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.StableZero
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Basic

/-! Stability of injectivity and image coverage on concentric compact parameter disks. -/
noncomputable section
open Set Metric Filter Function Manifold
open scoped Topology ContDiff
namespace DifferentialGeometry.HarmonicRadius
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform displacement at most η on a closed disk gives exact coverage of its
concentric disk of radius r−η. -/
theorem closedBall_subset_image_of_close_id (b : E) {r η : ℝ} (hr : 0 < r) (f : E → E)
    (hc : ContinuousOn f (closedBall b r)) (he : ∀ z ∈ closedBall b r, dist (f z) z ≤ η) :
    closedBall b (r-η) ⊆ f '' closedBall b r := by
  let T (z : closedBall (0 : E) 1) := b + r • z.val
  have ht z : T z ∈ closedBall b r := by
    change dist (b + r • (z : E)) b ≤ r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have h := mem_closedBall_zero_iff.mp z.property
    simpa using mul_le_mul_of_nonneg_left h hr.le
  have hT : Continuous T := continuous_const.add (continuous_const.smul continuous_subtype_val)
  have hh := closedBall_subset_range_of_disk_close_affine b hr (f ∘ T)
    (hc.comp_continuous hT ht) (fun z => he _ (ht z))
  rintro y hy
  obtain ⟨z, hz⟩ := hh hy
  exact ⟨T z, ht z, hz⟩

end DifferentialGeometry.HarmonicRadius
