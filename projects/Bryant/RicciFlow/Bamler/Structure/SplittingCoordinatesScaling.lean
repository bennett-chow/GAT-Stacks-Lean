/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingBandScaling

/-! # Literal coordinate transport under parabolic scaling -/

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- Coordinates rescale in length, while their time argument follows
the inverse physical time rescaling. -/
def rescaledSplittingCoordinates {ι M : Type*} (c t₀ : ℝ) (y : ι → ℝ → M → ℝ) :
    ι → ℝ → M → ℝ := fun i t x => Real.sqrt c * y i (t₀ + t / c) x

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Closed-band smoothness is preserved, without assuming anything
about the original coordinate functions outside their band. -/
theorem rescaledSplittingCoordinates_smooth {ι : Type*} {y : ι → ℝ → M → ℝ}
    {T ε r : ℝ} {c : ℝ} (hc : 0 < c) (t₀ : ℝ)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i))
      (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ)) (i : ι) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (rescaledSplittingCoordinates c t₀ y i))
      (Icc (splittingStart (c * (T - t₀)) ε (Real.sqrt c * r))
        (splittingEnd (c * (T - t₀)) ε (Real.sqrt c * r)) ×ˢ univ) := by
  have hψ : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞
      (fun z : ℝ × M => (t₀ + z.1 / c, z.2)) := by
    have hh : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞
        (fun z : ℝ × M => (t₀ + z.1 * c⁻¹, z.2)) :=
      (contMDiff_const.add (contMDiff_fst.mul contMDiff_const)).prodMk contMDiff_snd
    simpa only [div_eq_mul_inv] using hh
  apply contMDiffOn_const.mul ((hy i).comp hψ.contMDiffOn ?_)
  intro z hz
  refine ⟨?_, hz.2⟩
  exact (Set.ext_iff.mp (preimage_splitting_band_rescaled hc t₀ T ε r) z.1).mpr hz.1

end RicciFlow.Bamler.Structure
