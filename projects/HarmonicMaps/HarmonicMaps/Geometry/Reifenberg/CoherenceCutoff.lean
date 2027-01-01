/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.CoherenceDini

/-!
# Raising the cutoff decreases coherence and its extended Dini cost

The assigned planes and query domain remain fixed. Raising the cutoff removes
actual queries and shortens the integration interval, without a positive cutoff,
finite integral, or carrier identification. Source: working2026-10-26-v82,
Chapter6, discussion following compatible finite truncations.
-/

open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Reifenberg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Raising the cutoff on the queried domain can only decrease the actual
clipped-plane supremum. This includes zero and negative base radii. -/
theorem coherenceError_antitone_cutoff {D : Set E} {c c' : E → ℝ}
    (L : E → ℝ → AffineSubspace ℝ E) (hcut : ∀ y ∈ D, c y ≤ c' y)
    (x : E) (r A : ℝ) :
    coherenceError D c' L x r A ≤ coherenceError D c L x r A := by
  unfold coherenceError
  refine iSup_mono fun y₁ => iSup_mono fun hy₁ =>
    iSup_mono fun y₂ => iSup_mono fun hy₂ =>
    iSup_mono fun s₁ => iSup_mono fun s₂ => ?_
  refine iSup_le fun hl₁ => le_iSup_of_le
    ((max_le_max_right _ (hcut y₁ hy₁.2)).trans_lt hl₁) ?_
  refine iSup_mono fun hh₁ => ?_
  refine iSup_le fun hl₂ => le_iSup_of_le
    ((max_le_max_right _ (hcut y₂ hy₂.2)).trans_lt hl₂) ?_
  exact le_rfl

/-- The same raised-cutoff family has no larger extended Dini cost on the
same upper window. No finite integral, positive lower cutoff or smallness
assumption is needed. The base must lie in the cutoff comparison domain. -/
theorem lintegral_sq_coherenceError_antitone_cutoff
    {D : Set E} {c c' : E → ℝ} (L : E → ℝ → AffineSubspace ℝ E)
    (hcut : ∀ y ∈ D, c y ≤ c' y) {x : E} (hx : x ∈ D) (R A : ℝ) :
    (∫⁻ s in Icc (c' x) R, coherenceError D c' L x s A ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤
    ∫⁻ s in Icc (c x) R, coherenceError D c L x s A ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)) := by
  apply (lintegral_mono fun s =>
    pow_le_pow_left₀ zero_le (coherenceError_antitone_cutoff L hcut x s A) 2).trans
  exact lintegral_mono_set (Icc_subset_Icc (hcut x hx) le_rfl)

end Reifenberg
end
