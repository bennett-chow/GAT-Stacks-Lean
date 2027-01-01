/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.Quotient

/-! # Translation estimates for the commutator of an elliptic coefficient and convolution -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_translation_difference_sub_le {a : E → F} (ha : Differentiable ℝ a)
    {K α : ℝ≥0} (hD : HolderWith K α (fderiv ℝ a)) (x y z : E) :
    ‖(a x - a (x - z)) - (a y - a (y - z))‖ ≤
      (K : ℝ) * dist x y ^ (α : ℝ) * ‖z‖ := by
  let g := fun t : E => a (x + t) - a (y + t)
  have hshift (v t : E) : HasFDerivAt (fun t => a (v + t)) (fderiv ℝ a (v + t)) t := by
    simpa [Function.comp_def] using (ha (v + t)).hasFDerivAt.comp t
      ((hasFDerivAt_id t).const_add v)
  have hder t : HasFDerivAt g (fderiv ℝ a (x + t) - fderiv ℝ a (y + t)) t :=
    (hshift x t).sub (hshift y t)
  have hbound t : ‖fderiv ℝ g t‖ ≤ (K : ℝ) * dist x y ^ (α : ℝ) := by
    rw [(hder t).fderiv, ← dist_eq_norm]
    simpa only [dist_add_right] using hD.dist_le (x + t) (y + t)
  have hh := (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => (hder t).differentiableAt) (fun t _ => hbound t)
    (x := -z) (mem_univ _) (y := 0) (mem_univ _)
  have hid : (a x - a (x - z)) - (a y - a (y - z)) = g 0 - g (-z) := by
    simp only [g, add_zero, ← sub_eq_add_neg]; abel
  simpa only [hid, zero_sub, norm_neg, neg_neg] using hh

theorem norm_commutator_integrand_sub_le {a v : E → ℝ} (ha : Differentiable ℝ a)
    {K α L V J : ℝ≥0} (haD : HolderWith K α (fderiv ℝ a)) (haL : LipschitzWith L a)
    (hv : HolderWith V α v) (hb : ∀ x, ‖v x‖ ≤ J) (x y z : E) :
    ‖(a x - a (x - z)) * v (x - z) - (a y - a (y - z)) * v (y - z)‖ ≤
      ((K : ℝ) * J + L * V) * ‖z‖ * dist x y ^ (α : ℝ) := by
  let X := a x - a (x - z)
  let Y := a y - a (y - z)
  have hd := norm_translation_difference_sub_le ha haD x y z
  have hY : ‖Y‖ ≤ (L : ℝ) * ‖z‖ := by
    simpa only [Y, dist_eq_norm, sub_sub_cancel] using haL.dist_le_mul y (y - z)
  have hV : ‖v (x - z) - v (y - z)‖ ≤ (V : ℝ) * dist x y ^ (α : ℝ) := by
    simpa only [← dist_eq_norm, dist_sub_right] using hv.dist_le (x - z) (y - z)
  change ‖X * _ - Y * _‖ ≤ _
  rw [show X * v (x - z) - Y * v (y - z) =
      (X - Y) * v (x - z) + Y * (v (x - z) - v (y - z)) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ((K : ℝ) * dist x y ^ (α : ℝ) * ‖z‖) * J +
        ((L : ℝ) * ‖z‖) * (V * dist x y ^ (α : ℝ)) :=
      add_le_add (mul_le_mul hd (hb _) (norm_nonneg _) (by positivity))
        (mul_le_mul hY hV (norm_nonneg _) (by positivity))
    _ = _ := by ring

end DifferentialGeometry.HarmonicRadius
