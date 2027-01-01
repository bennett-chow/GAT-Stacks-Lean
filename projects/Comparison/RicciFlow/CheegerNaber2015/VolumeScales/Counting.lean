/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Order.LargeDrops
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dyadic scale counts

In Cheeger--Naber Definition 8.13 the test spans four dyadic steps from
`4 r` to `r / 4`. At indices zero and one the outer radius exceeds one.
-/

noncomputable section

open Set

namespace DifferentialGeometry.VolumeScales

/-- The dyadic sequence of radii starting at one. -/
def dyadicRadius (α : ℕ) : ℝ := (1 / 2 : ℝ) ^ α

theorem dyadicRadius_pos (α : ℕ) : 0 < dyadicRadius α := pow_pos (by norm_num) _

theorem dyadicRadius_antitone : Antitone dyadicRadius :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- The strict adjacent-scale test in Lemma 8.15. -/
theorem encard_adjacent_dyadic_drops_le (P : ℝ → ℝ) (hP : MonotoneOn P (Ioi 0))
    (h₀ : ∀ r > 0, 0 ≤ P r) {C ε : ℝ} (hC : P 1 ≤ C) (hε : 0 < ε) :
    {a : ℕ | ε < |P (dyadicRadius (a + 1)) - P (dyadicRadius a)|}.encard ≤
      (⌊C / ε⌋₊ : ℕ) := by
  let f := fun a => P (dyadicRadius a)
  have hmono : Antitone f := fun a b hab =>
    hP (dyadicRadius_pos b) (dyadicRadius_pos a) (dyadicRadius_antitone hab)
  have h := hmono.encard_large_drops_le (L := 0) (fun i => h₀ _ (dyadicRadius_pos i)) hε 1
  have hsub : {a : ℕ | ε < |P (dyadicRadius (a + 1)) - P (dyadicRadius a)|} ⊆
      {a : ℕ | ε ≤ f a - f (a + 1)} := by
    intro a ha
    change ε < |f (a + 1) - f a| at ha
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono (Nat.le_succ a)))] at ha
    exact ha.le
  apply (encard_mono hsub).trans (h.trans ?_)
  simp only [Nat.cast_one, one_mul, sub_zero, f, dyadicRadius, pow_zero]
  exact_mod_cast Nat.floor_mono (div_le_div_of_nonneg_right hC hε.le)

/-- The threshold-inclusive four-step test in Corollary 8.21. The first
two scales account for the additive constant. Only the profile at radius
one enters the bound. -/
theorem encard_dyadic_bad_scales_le (P : ℝ → ℝ) (hP : MonotoneOn P (Ioi 0))
    (h₀ : ∀ r > 0, 0 ≤ P r) {C ε : ℝ} (hC : P 1 ≤ C) (hε : 0 < ε) :
    {a : ℕ | ε ≤ |P (4 * dyadicRadius a) - P (dyadicRadius a / 4)|}.encard ≤
      ((2 + ⌊4 * C / ε⌋₊ : ℕ) : ℕ∞) := by
  let f := fun a => P (dyadicRadius a)
  have hmono : Antitone f := fun a b hab =>
    hP (dyadicRadius_pos b) (dyadicRadius_pos a) (dyadicRadius_antitone hab)
  let T := {b : ℕ | ε ≤ f b - f (b + 4)}
  have hT := hmono.encard_large_drops_le (L := 0) (fun i => h₀ _ (dyadicRadius_pos i)) hε 4
  have hsub : {a : ℕ | ε ≤ |P (4 * dyadicRadius a) - P (dyadicRadius a / 4)|} ⊆
      {a : ℕ | a < 2} ∪ (fun b => b + 2) '' T := by
    intro a ha
    by_cases h : a < 2
    · exact Or.inl h
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
      refine Or.inr ⟨b, ?_, rfl⟩
      have ho : 4 * dyadicRadius (b + 2) = dyadicRadius b := by
        simp only [dyadicRadius, pow_add]
        ring
      have hi : dyadicRadius (b + 2) / 4 = dyadicRadius (b + 4) := by
        simp only [dyadicRadius, pow_add]
        ring
      change ε ≤ |P _ - P _| at ha
      rw [ho, hi, abs_of_nonneg (sub_nonneg.mpr (hmono (Nat.le_add_right b 4)))] at ha
      exact ha
  apply (encard_mono hsub).trans ((encard_union_le _ _).trans ?_)
  rw [Nat.encard_range, Nat.cast_add]
  apply add_le_add le_rfl
  apply (encard_image_le _ _).trans (hT.trans ?_)
  simp only [Nat.cast_ofNat, sub_zero, f, dyadicRadius, pow_zero]
  exact_mod_cast Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 4)) hε.le)

end DifferentialGeometry.VolumeScales
