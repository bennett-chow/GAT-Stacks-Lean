/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.Squash

/-!
# Displacement from local distances to the actual center planes

Each active center can use its own local chart. The resulting normal-distance
bound controls the full stopped transition by nonnegativity and the upper
bound one on the sum of the actual weights. No comparison-plane loss occurs.
-/
open Set Metric EuclideanGeometry
open scoped NNReal
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Distances to each actual center plane on its one-third-scale neighborhood
bound the displacement of the actual squash at a point. Centers outside these
neighborhoods need no estimate; the point need not lie in the original unit ball. -/
theorem dist_squash_le_of_local_infDist_le (n : ℕ) {z : E} {ε : ℝ} (hε : 0 ≤ ε)
    (hnear : ∀ a : ↥(d.centers n),
      z ∈ ball (a : E) ((2 * (1 / 1000 : ℝ) ^ n) / 3) →
      infDist z (extendedPlane c L (partitionScale d.cutoff n) a
        (2 * (1 / 1000 : ℝ) ^ n) : Set E) ≤ ε) :
    dist (d.squash hF n z) z ≤ ε := by
  classical
  let r := 2 * (1 / 1000 : ℝ) ^ n
  let Q (a : ↥(d.centers n)) := extendedPlane c L (partitionScale d.cutoff n) a r
  have hr : 0 < r := by dsimp [r]; positivity
  have hσ (a : ↥(d.centers n)) : partitionScale d.cutoff n a ≤ r := by
    rw [d.scale_eq_of_cutoff_eq_one n (d.center_core n a.property)]
  let : ∀ a, Nonempty (Q a) := fun a =>
    hF.extendedPlane_nonempty (d.original_center hF n) hr (hσ a)
  have hterm (a : ↥(d.centers n)) :
      ‖d.weight n a z • ((orthogonalProjection (Q a) z : E) - z)‖ ≤ d.weight n a z * ε := by
    by_cases ha : d.weight n a z = 0
    · simp only [ha, zero_smul, norm_zero, zero_mul, le_refl]
    have hsupport : z ∈ tsupport (d.weight n a) := subset_tsupport _ ha
    have hd : dist z a ≤ 4 * (r / 1000) := d.weight_support n a a.property hsupport
    have hzball : z ∈ ball (a : E) (r / 3) := by
      change dist z a < r / 3
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (d.weight_nonneg n a a.property z)]
    apply mul_le_mul_of_nonneg_left _ (d.weight_nonneg n a a.property z)
    rw [norm_sub_rev, ← dist_eq_norm, dist_orthogonalProjection_eq_infDist]
    exact hnear a hzball
  have hsum : (∑ a : ↥(d.centers n), d.weight n a z) = d.cutoff n z := by
    calc
      _ = ∑ a ∈ d.centers n, d.weight n a z :=
        Finset.sum_coe_sort (d.centers n) (fun a => d.weight n a z)
      _ = _ := d.sum_weight n z
  rw [dist_eq_norm]
  unfold squash
  rw [add_sub_cancel_left]
  calc
    _ ≤ ∑ a : ↥(d.centers n),
        ‖d.weight n a z • ((orthogonalProjection (Q a) z : E) - z)‖ := norm_sum_le _ _
    _ ≤ ∑ a : ↥(d.centers n), d.weight n a z * ε := Finset.sum_le_sum fun a _ => hterm a
    _ = d.cutoff n z * ε := by rw [← Finset.sum_mul, hsum]
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (d.cutoff_range n z).2 hε
    _ = ε := one_mul _

end Reifenberg.CutoffData
