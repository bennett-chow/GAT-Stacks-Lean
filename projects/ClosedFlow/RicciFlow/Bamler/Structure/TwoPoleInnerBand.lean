/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostSelfsimilar

/-! # A common inner selfsimilarity band for two ordered poles -/

set_option autoImplicit false
noncomputable section
open Set

namespace RicciFlow.Bamler.Structure

/-- An inner tolerance containing a backward band of length L ending θ
before the first pole, when the second pole lies at most G later. -/
def twoPoleInnerBand (θ L G : ℝ) : ℝ :=
  min (θ / 2) (1 / (2 + |L| + |G|))

theorem twoPoleInnerBand_spec {θ : ℝ} (hθ : 0 < θ) (L G : ℝ) :
    twoPoleInnerBand θ L G ∈ Ioo (0 : ℝ) 1 ∧
      twoPoleInnerBand θ L G ≤ θ ∧
        |L| + |G| ≤ (twoPoleInnerBand θ L G)⁻¹ := by
  have hη : 0 < twoPoleInnerBand θ L G := by
    unfold twoPoleInnerBand
    positivity
  have hup : twoPoleInnerBand θ L G ≤ 1 / (2 + |L| + |G|) := min_le_right _ _
  have hden : (2 : ℝ) ≤ 2 + |L| + |G| := by linarith only [abs_nonneg L, abs_nonneg G]
  have hhalf : twoPoleInnerBand θ L G ≤ 1 / 2 :=
    hup.trans (one_div_le_one_div_of_le (by norm_num) hden)
  have hinv := inv_anti₀ hη hup
  simp only [one_div, inv_inv] at hinv
  refine ⟨⟨hη, hhalf.trans_lt (by norm_num)⟩, ?_, ?_⟩
  · exact (min_le_left _ _).trans (by linarith only [hθ])
  · linarith only [hinv]

/-- A single explicitly chosen inner tolerance contains the target band
for both poles. The pole times may coincide. -/
theorem two_pole_long_band_subset_inner_bands {T U θ L G : ℝ}
    (hθ : 0 < θ) (horder : T ≤ U) (hgap : U - T ≤ G) :
    let η := twoPoleInnerBand θ L G
    (Icc (T - L) (T - θ) ⊆ Icc (splittingStart T η 1) (splittingEnd T η 1)) ∧
      (Icc (T - L) (T - θ) ⊆ Icc (splittingStart U η 1) (splittingEnd U η 1)) := by
  have hη := twoPoleInnerBand_spec hθ L G
  have hL : L ≤ (twoPoleInnerBand θ L G)⁻¹ :=
    (le_abs_self L).trans ((le_add_of_nonneg_right (abs_nonneg G)).trans hη.2.2)
  have hLG : L + G ≤ (twoPoleInnerBand θ L G)⁻¹ :=
    (add_le_add (le_abs_self L) (le_abs_self G)).trans hη.2.2
  constructor
  · intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    exact ⟨by linarith only [ht.1, hL], by linarith only [ht.2, hη.2.1]⟩
  · intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    exact ⟨by linarith only [ht.1, hgap, hLG],
      by linarith only [ht.2, hη.2.1, horder]⟩

end RicciFlow.Bamler.Structure
