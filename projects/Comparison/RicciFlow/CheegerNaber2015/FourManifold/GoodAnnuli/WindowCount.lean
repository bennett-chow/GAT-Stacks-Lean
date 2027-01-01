/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeDropCount
import RicciFlow.CheegerNaber2015.VolumeScales.Counting

/-! A uniform count for wide annular windows at dyadic scales below a fixed cutoff. -/
noncomputable section
open Set Filter
open scoped Topology
namespace DifferentialGeometry.FourManifold
open VolumeScales

/-- Discard a bounded initial segment of scales so both the geometric cutoff and the
initial volume budget apply at every remaining scale. -/
theorem exists_dyadic_window_start {L t : ℝ} (hL : 1 ≤ L) (ht : 0 < t) :
    ∃ j : ℕ, dyadicRadius j ≤ t ∧ L * dyadicRadius j ≤ 1 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1)
  have hi := inv_pos.mpr (zero_lt_one.trans_le hL)
  obtain ⟨j, hj⟩ := (h.eventually_lt_const (lt_min ht hi)).exists
  refine ⟨j, (hj.trans_le (min_le_left ..)).le, ?_⟩
  have hh : dyadicRadius j ≤ 1/L := by
    simpa [one_div, dyadicRadius] using (hj.trans_le (min_le_right ..)).le
  linarith [(le_div_iff₀ (zero_lt_one.trans_le hL)).mp hh, mul_comm L (dyadicRadius j)]

/-- The exceptional set includes its initial discarded scales. The per-point count depends
only on the total log-volume budget and the fixed threshold and window. -/
theorem encard_wide_dyadic_windows (P : ℝ → ℝ) (hP : MonotoneOn P (Ioi 0))
    (h₀ : ∀ r > 0, 0 ≤ P r) {L η V : ℝ} (hL : 1 ≤ L) (hη : 0 < η) (hV : P 1 ≤ V)
    (j m : ℕ) (hj : L * dyadicRadius j ≤ 1) (hm : dyadicRadius m * L ≤ L⁻¹) :
    {i : ℕ | i < j ∨ η ≤ P (L * dyadicRadius i) - P (dyadicRadius i / L)}.encard ≤
      ((j + ⌊(m : ℝ) * V / η⌋₊ : ℕ) : ℕ∞) := by
  have hp := zero_lt_one.trans_le hL
  let f (b : ℕ) := P (L * dyadicRadius (j+b))
  have hf : Antitone f := fun a b hab =>
    hP (mul_pos hp (dyadicRadius_pos _)) (mul_pos hp (dyadicRadius_pos _))
      (mul_le_mul_of_nonneg_left (dyadicRadius_antitone (Nat.add_le_add_left hab j)) hp.le)
  have hbudget := hf.encard_large_drops_le (L := 0)
    (fun i => h₀ _ (mul_pos hp (dyadicRadius_pos _))) hη m
  let T := {b : ℕ | η ≤ f b - f (b+m)}
  have hsub : {i : ℕ | i < j ∨ η ≤ P (L * dyadicRadius i) - P (dyadicRadius i / L)} ⊆
      {i : ℕ | i < j} ∪ (fun b => j+b) '' T := by
    intro i hi
    by_cases hb : i < j
    · exact Or.inl hb
    obtain ⟨b, rfl⟩ : ∃ b, i = j+b := ⟨i-j, by omega⟩
    refine Or.inr ⟨b, (hi.resolve_left hb).trans (sub_le_sub_left (hP
      (mul_pos hp (dyadicRadius_pos _)) (div_pos (dyadicRadius_pos _) hp) ?_) _), rfl⟩
    have hmul := mul_le_mul_of_nonneg_right hm (dyadicRadius_pos (j+b)).le
    calc
      L * dyadicRadius (j+(b+m)) = (dyadicRadius m * L) * dyadicRadius (j+b) := by
        simp only [dyadicRadius, pow_add]; ring
      _ ≤ _ := hmul.trans_eq (by rw [div_eq_inv_mul])
  apply (encard_mono hsub).trans ((encard_union_le _ _).trans ?_)
  rw [Nat.encard_range, Nat.cast_add]
  apply add_le_add le_rfl
  refine (encard_image_le _ _).trans (hbudget.trans ?_)
  have hstart : f 0 ≤ V := by
    simpa only [f, Nat.add_zero] using
      (hP (mul_pos hp (dyadicRadius_pos j)) (show (0 : ℝ) < 1 by norm_num) hj).trans hV
  simp only [sub_zero]
  exact_mod_cast Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hstart (Nat.cast_nonneg m)) hη.le)

end DifferentialGeometry.FourManifold
