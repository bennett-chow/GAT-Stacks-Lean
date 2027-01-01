/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Explicit spatial variation of the mixed Pythagorean defect, using
the same map's actual distance bound and the original potential. -/

noncomputable section
namespace RicciFlow.Geometry
private theorem abs_half_sq_dist_sub_le
    {α : Type*} [PseudoMetricSpace α] (x z y : α) {B : ℝ}
    (hx : dist x y ≤ B) (hz : dist z y ≤ B) :
    |dist x y ^ 2 / 2 - dist z y ^ 2 / 2| ≤ B * dist x z := by
  have hdiff : |dist x y - dist z y| ≤ dist x z := abs_dist_sub_le x z y
  have heq : dist x y ^ 2 / 2 - dist z y ^ 2 / 2 =
      (dist x y - dist z y) * ((dist x y + dist z y) / 2) := by ring
  rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (dist x y + dist z y) / 2)]
  calc
    _ ≤ dist x z * ((dist x y + dist z y) / 2) :=
      mul_le_mul_of_nonneg_right hdiff (by positivity)
    _ ≤ dist x z * B := mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
    _ = _ := mul_comm _ _
/-- The mixed Pythagorean cost has an explicit first-endpoint modulus
where the flow is an approximate isometry and the original potential is
Lipschitz. All distance bounds refer to the actual endpoints. -/
theorem abs_pythagorean_defect_le_of_anchor
    {α : Type*} [PseudoMetricSpace α] (F : α → α) (f : α → ℝ)
    (x z y : α) {B T L ρ σ t : ℝ}
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hFx : dist (F x) y ≤ B) (hFz : dist (F z) y ≤ B)
    (hxy : dist x y ≤ B) (hzy : dist z y ≤ B)
    (hF : dist (F x) (F z) ≤ dist x z + σ)
    (hf : |f x - f z| ≤ L * dist x z) (ht : |t| ≤ T) (hρ : dist x z ≤ ρ) :
    |dist (F x) y ^ 2 / 2 - dist x y ^ 2 / 2 - t * (f x - f y) - t ^ 2 / 2| ≤
      |dist (F z) y ^ 2 / 2 - dist z y ^ 2 / 2 - t * (f z - f y) - t ^ 2 / 2| +
        (2 * B + T * L) * ρ + B * σ := by
  let P := fun w => dist (F w) y ^ 2 / 2 - dist w y ^ 2 / 2 - t * (f w - f y) - t ^ 2 / 2
  have heq : P x - P z =
      (dist (F x) y ^ 2 / 2 - dist (F z) y ^ 2 / 2) -
        (dist x y ^ 2 / 2 - dist z y ^ 2 / 2) - t * (f x - f z) := by dsimp [P]; ring
  have hm : |t * (f x - f z)| ≤ T * (L * dist x z) := by
    rw [abs_mul]
    exact mul_le_mul ht hf (abs_nonneg _) hT
  have hb : |P x - P z| ≤ (2 * B + T * L) * ρ + B * σ := calc
    _ ≤ |dist (F x) y ^ 2 / 2 - dist (F z) y ^ 2 / 2| +
        |dist x y ^ 2 / 2 - dist z y ^ 2 / 2| + |t * (f x - f z)| := by
      rw [heq]
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ B * dist (F x) (F z) + B * dist x z + T * (L * dist x z) :=
      add_le_add (add_le_add (abs_half_sq_dist_sub_le _ _ _ hFx hFz)
        (abs_half_sq_dist_sub_le _ _ _ hxy hzy)) hm
    _ ≤ B * (dist x z + σ) + B * dist x z + T * (L * dist x z) := by
      gcongr
    _ = (2 * B + T * L) * dist x z + B * σ := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hρ
      (by positivity : 0 ≤ 2 * B + T * L)) le_rfl
  have htri : |P x| ≤ |P z| + |P x - P z| := by
    have hh := abs_add_le (P x - P z) (P z)
    rw [sub_add_cancel] at hh
    exact hh.trans_eq (add_comm _ _)
  exact htri.trans (by simpa only [P, add_assoc] using add_le_add (le_rfl : |P z| ≤ |P z|) hb)
end RicciFlow.Geometry
