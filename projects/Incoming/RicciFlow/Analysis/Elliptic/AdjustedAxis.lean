/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ConformalLevi
import RicciFlow.Analysis.Elliptic.NormalAxis

/-! # The primitive on the distinguished normal axis after flat subtraction -/

open Complex Filter
open scoped ContDiff Topology

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : E → ℝ} {φ : ℂ → ℂ}

/-- The full old primitive is four times A. Along the axis φ is a
local holomorphic lift of the flat coordinate, with arbitrary origin. -/
noncomputable def adjustedAxis (A : E → ℝ) (u v : E) (r c : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℝ :=
  4 * A (axisMap u v (r * z)) - 2 * c * (φ z).re ^ 2

/-- Smoothness of the representative of the corrected germ. -/
theorem adjustedAxis_contDiff (ha : ContDiff ℝ ∞ A) (u v : E) (r c : ℝ)
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (adjustedAxis A u v r c φ) :=
  (contDiff_const.mul ((ha.comp (axisMap_contDiff u v)).comp
    (contDiff_const.mul contDiff_id))).sub
      (contDiff_const.mul ((reCLM.contDiff.comp hφ).pow 2))

/-- The old entry minus the required flat term, with the two
normalizations and the speed of the projected line made explicit. -/
theorem diskLevi_adjustedAxis (ha : ContDiff ℝ ∞ A) (u v : E) (r c : ℝ)
    (hφ : ContDiff ℝ ∞ φ)
    (cr : ∀ᶠ w in 𝓝 (0 : ℂ), fderiv ℝ φ w I = I * fderiv ℝ φ w 1) :
    diskLevi (adjustedAxis A u v r c φ) 0 =
      r ^ 2 * planeLaplacian u v A 0 - c * ‖fderiv ℝ φ 0 1‖ ^ 2 := by
  let G := fun z : ℂ => 4 * A (axisMap u v (r * z))
  let H := fun z : ℂ => 2 * c * (φ z).re ^ 2
  have hg : ContDiff ℝ ∞ G :=
    contDiff_const.mul ((ha.comp (axisMap_contDiff u v)).comp (contDiff_const.mul contDiff_id))
  have hh : ContDiff ℝ ∞ H := contDiff_const.mul ((reCLM.contDiff.comp hφ).pow 2)
  have eq : adjustedAxis A u v r c φ = fun y => G y + -H y := by
    funext z
    exact sub_eq_add_neg _ _
  rw [eq, diskLevi_add hg hh.neg, diskLevi_neg hh]
  unfold G H
  rw [diskLevi_four_axis ha, diskLevi_flat_lift hφ cr, sub_eq_add_neg]

end Real
