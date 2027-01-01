/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.Splitting

/-! # Exact parabolic scaling of the splitting time band -/

set_option autoImplicit false
open Set

namespace RicciFlow.Bamler.Structure

/-- The earlier endpoint transforms by the physical affine time map. -/
theorem splittingStart_rescaled {c : ℝ} (hc : 0 < c) (t₀ T ε r : ℝ) :
    splittingStart (c * (T - t₀)) ε (Real.sqrt c * r) =
      c * (splittingStart T ε r - t₀) := by
  simp only [splittingStart, mul_pow, Real.sq_sqrt hc.le]
  ring

/-- The later endpoint transforms by the same physical affine time map. -/
theorem splittingEnd_rescaled {c : ℝ} (hc : 0 < c) (t₀ T ε r : ℝ) :
    splittingEnd (c * (T - t₀)) ε (Real.sqrt c * r) =
      c * (splittingEnd T ε r - t₀) := by
  simp only [splittingEnd, mul_pow, Real.sq_sqrt hc.le]
  ring

/-- The entire closed band is the affine preimage of the original band,
including empty and singleton cases, without conditions on epsilon or r. -/
theorem preimage_splitting_band_rescaled {c : ℝ} (hc : 0 < c) (t₀ T ε r : ℝ) :
    (fun t : ℝ => t₀ + t / c) ⁻¹' Icc (splittingStart T ε r) (splittingEnd T ε r) =
      Icc (splittingStart (c * (T - t₀)) ε (Real.sqrt c * r))
        (splittingEnd (c * (T - t₀)) ε (Real.sqrt c * r)) := by
  rw [splittingStart_rescaled hc, splittingEnd_rescaled hc]
  simp only [mul_comm c]
  ext t
  simp only [mem_preimage, mem_Icc]
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    · apply (le_div_iff₀ hc).mp
      linarith only [hl]
    · apply (div_le_iff₀ hc).mp
      linarith only [hu]
  · rintro ⟨hl, hu⟩
    have hl' := (le_div_iff₀ hc).mpr hl
    have hu' := (div_le_iff₀ hc).mpr hu
    constructor <;> linarith only [hl', hu']

end RicciFlow.Bamler.Structure
