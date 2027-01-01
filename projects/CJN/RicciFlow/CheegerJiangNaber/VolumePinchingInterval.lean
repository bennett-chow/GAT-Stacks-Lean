/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.VolumeRatio

/-! Pinching restricts to any pair of intermediate radii, including an inner
density radius zero. Finiteness is explicit before taking real values. -/

noncomputable section
open scoped ENNReal NNReal
namespace CheegerJiangNaber

theorem VolumeRatioPinched.abs_sub_toReal_lt_of_between
    {V : ℝ≥0 → ℝ≥0∞} (hV : Antitone V) (hfinite : ∀ r, V r ≠ ⊤)
    {l u a b ε : ℝ≥0} (h : VolumeRatioPinched (V u) (V l) ε)
    (hla : l ≤ a) (hau : a ≤ u) (hlb : l ≤ b) (hbu : b ≤ u) :
    |(V a).toReal - (V b).toReal| < (ε : ℝ) := by
  have haL := ENNReal.toReal_mono (hfinite l) (hV hla)
  have hbL := ENNReal.toReal_mono (hfinite l) (hV hlb)
  have haU := ENNReal.toReal_mono (hfinite a) (hV hau)
  have hbU := ENNReal.toReal_mono (hfinite b) (hV hbu)
  have hp := (volumeRatioPinched_iff_abs_toReal (hfinite u) (hfinite l)).mp h
  obtain ⟨hlo, hup⟩ := abs_lt.mp hp
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end CheegerJiangNaber
