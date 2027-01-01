/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.Coherence

/-!
# Exact coherence comparison with an unchanged clipping window

The comparison is purely definitional:
both center windows and both clipping balls agree, while the lower query bound
is weakened. No Reifenberg hypothesis, dimension assumption, finiteness, or
monotonicity of clipped Hausdorff distance under changing balls is used.
-/
open Set Metric
open scoped ENNReal
noncomputable section
namespace Reifenberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Set E} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E} {x : E}

/-- Query containment on exactly the same clipping ball gives the exact
normalization ratio. The extended-valued errors may be infinite. -/
theorem coherenceError_le_of_eq_clipping_window {r R A B : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hwindow : A * R = B * r)
    (hquery : r / B ≤ R / A) :
    coherenceError D c L x R A ≤
      coherenceError D c L x r B * ENNReal.ofReal r / ENNReal.ofReal R := by
  have hlocal := (coherenceError_le_iff (D := D) (c := c) (L := L)
    (x := x) (A := B) hr).mp (le_refl (coherenceError D c L x r B))
  apply (coherenceError_le_iff hR).mpr
  intro y₁ hy₁ y₂ hy₂ s₁ s₂ hl₁ hh₁ hl₂ hh₂
  rw [ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hR).ne' ENNReal.ofReal_ne_top]
  have hy₁' : y₁ ∈ ball x (B * r) ∩ D := by simpa only [hwindow] using hy₁
  have hy₂' : y₂ ∈ ball x (B * r) ∩ D := by simpa only [hwindow] using hy₂
  have hh₁' : s₁ < min (B * r) 2 := by simpa only [hwindow] using hh₁
  have hh₂' : s₂ < min (B * r) 2 := by simpa only [hwindow] using hh₂
  simpa only [hwindow] using hlocal y₁ hy₁' y₂ hy₂' s₁ s₂
    ((max_le_max_left _ hquery).trans_lt hl₁) hh₁'
    ((max_le_max_left _ hquery).trans_lt hl₂) hh₂'

end Reifenberg
