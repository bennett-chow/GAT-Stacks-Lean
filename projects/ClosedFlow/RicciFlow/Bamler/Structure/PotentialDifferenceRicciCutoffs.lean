/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.TwoPoleInnerBand

/-! # Numerical cutoffs for the small-gap and almost-static alternatives -/

set_option autoImplicit false
noncomputable section
open Set

namespace RicciFlow.Bamler.Structure

/-- A gap small enough for a uniform Ricci-energy bound B to contribute
at most half the requested error. -/
def potentialDifferenceRicciGapCutoff (β B ζ : ℝ) : ℝ :=
  min β (min 1 (Real.sqrt (ζ / (4 * (1 + |B|)))))

theorem potentialDifferenceRicciGapCutoff_spec {β ζ : ℝ}
    (hβ : 0 < β) (hζ : 0 < ζ) (B : ℝ) :
    0 < potentialDifferenceRicciGapCutoff β B ζ ∧
      potentialDifferenceRicciGapCutoff β B ζ ≤ β ∧
      potentialDifferenceRicciGapCutoff β B ζ ≤ 1 ∧
      2 * (potentialDifferenceRicciGapCutoff β B ζ) ^ 2 * B ≤ ζ / 2 := by
  let κ := potentialDifferenceRicciGapCutoff β B ζ
  have hden : 0 < 4 * (1 + |B|) := by positivity
  have hκ : 0 < κ := by dsimp only [κ, potentialDifferenceRicciGapCutoff]; positivity
  have hb : κ ≤ Real.sqrt (ζ / (4 * (1 + |B|))) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsq : κ ^ 2 ≤ ζ / (4 * (1 + |B|)) := by
    have hm := mul_self_le_mul_self hκ.le hb
    have hr := Real.sq_sqrt (div_nonneg hζ.le hden.le)
    nlinarith only [hm, hr]
  have hmul := (le_div_iff₀ hden).mp hsq
  have hB := mul_le_mul_of_nonneg_left (le_abs_self B) (sq_nonneg κ)
  exact ⟨hκ, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    by nlinarith only [hmul, hB, sq_nonneg κ]⟩

/-- An almost-static tolerance small enough to contain the whole target
band and control the Ricci remainder for every allowed pole gap. -/
def potentialDifferenceStaticTolerance (θ L β ζ : ℝ) : ℝ :=
  min (twoPoleInnerBand θ L 0 / 2) (ζ / (4 * (1 + β⁻¹ ^ 2)))

theorem potentialDifferenceStaticTolerance_spec {θ ζ : ℝ}
    (hθ : 0 < θ) (hζ : 0 < ζ) (L β : ℝ) :
    potentialDifferenceStaticTolerance θ L β ζ ∈ Ioo (0 : ℝ) 1 ∧
      potentialDifferenceStaticTolerance θ L β ζ ≤ twoPoleInnerBand θ L 0 ∧
      2 * β⁻¹ ^ 2 * potentialDifferenceStaticTolerance θ L β ζ ≤ ζ / 2 := by
  let e := potentialDifferenceStaticTolerance θ L β ζ
  have hη := twoPoleInnerBand_spec hθ L 0
  have hηpos : 0 < twoPoleInnerBand θ L 0 := hη.1.1
  have hden : 0 < 4 * (1 + β⁻¹ ^ 2) := by positivity
  have he : 0 < e := by dsimp only [e, potentialDifferenceStaticTolerance]; positivity
  have hhalf : e ≤ twoPoleInnerBand θ L 0 / 2 := min_le_left _ _
  have hb : e ≤ ζ / (4 * (1 + β⁻¹ ^ 2)) := min_le_right _ _
  have hmul := (le_div_iff₀ hden).mp hb
  exact ⟨⟨he, by linarith only [hhalf, hη.1.2]⟩,
    by linarith only [hhalf, hη.1.1], by nlinarith only [hmul, he.le]⟩

end RicciFlow.Bamler.Structure
