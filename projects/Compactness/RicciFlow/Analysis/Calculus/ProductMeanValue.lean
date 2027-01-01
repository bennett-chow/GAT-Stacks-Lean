/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue

/-! # Mean-value bounds from separate derivatives on convex products -/
set_option autoImplicit false
noncomputable section
open Set
open scoped NNReal
namespace RicciFlow.Analysis.Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Separate actual time and spatial derivative bounds control differences on a
convex product. The time derivative is taken within the original time set, so
closed interval endpoints require no extension. -/
theorem norm_sub_le_of_partial_bounds
    {J : Set ℝ} {U : Set E} (hJ : Convex ℝ J) (hU : Convex ℝ U)
    {f : ℝ → E → F} {T X : ℝ}
    (htime : ∀ x ∈ U, DifferentiableOn ℝ (fun t => f t x) J)
    (hspace : ∀ t ∈ J, ∀ x ∈ U, DifferentiableAt ℝ (f t) x)
    (hT : ∀ t ∈ J, ∀ x ∈ U, ‖derivWithin (fun s => f s x) J t‖ ≤ T)
    (hX : ∀ t ∈ J, ∀ x ∈ U, ‖fderiv ℝ (f t) x‖ ≤ X)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖f t x - f s y‖ ≤ T * |t - s| + X * ‖x - y‖ := by
  have htimebound : ‖f t x - f s x‖ ≤ T * |t - s| := by
    simpa only [Real.norm_eq_abs] using
      hJ.norm_image_sub_le_of_norm_derivWithin_le (htime x hx)
        (fun z hz => hT z hz x hx) hs ht
  have hspacebound : ‖f s x - f s y‖ ≤ X * ‖x - y‖ :=
    hU.norm_image_sub_le_of_norm_fderiv_le (hspace s hs) (hX s hs) hy hx
  calc
    ‖f t x - f s y‖ ≤ ‖f t x - f s x‖ + ‖f s x - f s y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ T * |t - s| + X * ‖x - y‖ := add_le_add htimebound hspacebound

/-- Uniform separate derivative bounds supply one Lipschitz constant on the
entire convex spacetime product, for the standard product metric. -/
theorem lipschitzOnWith_of_partial_bounds
    {J : Set ℝ} {U : Set E} (hJ : Convex ℝ J) (hU : Convex ℝ U)
    {f : ℝ → E → F} (T X : ℝ≥0)
    (htime : ∀ x ∈ U, DifferentiableOn ℝ (fun t => f t x) J)
    (hspace : ∀ t ∈ J, ∀ x ∈ U, DifferentiableAt ℝ (f t) x)
    (hT : ∀ t ∈ J, ∀ x ∈ U, ‖derivWithin (fun s => f s x) J t‖ ≤ T)
    (hX : ∀ t ∈ J, ∀ x ∈ U, ‖fderiv ℝ (f t) x‖ ≤ X) :
    LipschitzOnWith (T + X) (Function.uncurry f) (J ×ˢ U) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro p hp q hq
  have hb := norm_sub_le_of_partial_bounds hJ hU htime hspace hT hX hq.1 hp.1 hp.2 hq.2
  simp only [dist_eq_norm, NNReal.coe_add]
  calc
    ‖f p.1 p.2 - f q.1 q.2‖ ≤ T * |p.1 - q.1| + X * ‖p.2 - q.2‖ := hb
    _ ≤ T * ‖p - q‖ + X * ‖p - q‖ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (by simpa only [Prod.fst_sub, Real.norm_eq_abs] using
          (norm_fst_le (p - q))) T.coe_nonneg
      · exact mul_le_mul_of_nonneg_left (norm_snd_le (p - q)) X.coe_nonneg
    _ = (↑T + ↑X) * ‖p - q‖ := (add_mul _ _ _).symm

end RicciFlow.Analysis.Calculus
