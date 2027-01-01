/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.GeometricScaleCover
import RicciFlow.Order.LargeDrops

/-! Counting the buffered volume drops which control exceptional cone-chart scales in CN13. -/

noncomputable section

open Set
open scoped NNReal

namespace Metric

/-- A fixed number of geometric steps spans any prescribed positive relative inner radius. -/
theorem exists_volume_window_length {γ : ℝ≥0} (hγ₁ : γ < 1)
    {L : ℝ} (hL : 1 ≤ L) : ∃ m : ℕ, (γ : ℝ) ^ m * L ≤ L⁻¹ := by
  have hLp := zero_lt_one.trans_le hL
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (mul_pos hLp hLp))
    (show (γ : ℝ) < 1 from hγ₁)
  refine ⟨m, ?_⟩
  have hx := mul_le_mul_of_nonneg_right hm.le hLp.le
  simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hLp.ne', mul_one] using hx

/-- Cover-chart failure forces a drop over a bounded sliding window in the original volume
profile. Each adjacent volume decrement is charged at most m times. -/
theorem exceptionalScales_card_le_of_volume_pinching {M : Type*} [MetricSpace M] (x : M)
    (P : ℝ → ℝ) (hP : MonotoneOn P (Ioi 0)) (h₀ : ∀ r > 0, 0 ≤ P r)
    {γ a D : ℝ≥0} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (ha : 0 < a) (hD : 0 < D)
    {L δ ε V : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) (hV : P (L * (D * a : ℝ≥0)) ≤ V)
    (m : ℕ) (hm : (γ : ℝ) ^ m * L ≤ L⁻¹)
    (hcone : ∀ i : ℕ, let R := D * geometricRadius a γ i
      P (L * R) - P ((R : ℝ) / L) ≤ δ → HasBasedConeChart 0 ε R x) (J : ℕ) :
    (exceptionalScales (fun y i => HasBasedConeChart 0 ε (D * geometricRadius a γ i) y) J x).card ≤
      ⌊(m : ℝ) * V / δ⌋₊ := by
  let R (i : ℕ) := D * geometricRadius a γ i
  let f (i : ℕ) := P (L * (R i : ℝ))
  have hLp := zero_lt_one.trans_le hL
  have hp (i : ℕ) : (0 : ℝ) < R i := by
    exact_mod_cast mul_pos hD (mul_pos (pow_pos hγ i) ha)
  have hmono : Antitone f := by
    intro i j hij
    apply hP (mul_pos hLp (hp j)) (mul_pos hLp (hp i))
    apply mul_le_mul_of_nonneg_left _ hLp.le
    exact_mod_cast mul_le_mul_of_nonneg_left (geometricRadius_antitone a hγ₁ hij) D.property
  have hf₀ (i : ℕ) : 0 ≤ f i := h₀ _ (mul_pos hLp (hp i))
  have hbudget := hmono.encard_large_drops_le hf₀ hδ m
  let S := exceptionalScales (fun y i => HasBasedConeChart 0 ε (R i) y) J x
  have hsub : (S : Set ℕ) ⊆ {i | δ ≤ f i - f (i + m)} := by
    intro i hi
    have hfail := (mem_exceptionalScales.mp (show i ∈ S from hi)).2
    have hgap := lt_of_not_ge (fun h => hfail (hcone i h))
    have hR : (R (i + m) : ℝ) = (γ : ℝ) ^ m * R i := by
      simp only [R, geometricRadius, NNReal.coe_mul, NNReal.coe_pow, pow_add]; ring
    have hsmall : L * (R (i + m) : ℝ) ≤ (R i : ℝ) / L := by
      rw [hR, div_eq_inv_mul]
      calc
        _ = ((γ : ℝ) ^ m * L) * R i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hm (hp i).le
    have hh := hP (mul_pos hLp (hp _)) (div_pos (hp i) hLp) hsmall
    exact hgap.le.trans (sub_le_sub_left hh _)
  have he := (encard_mono hsub).trans hbudget
  rw [encard_coe_eq_coe_finsetCard] at he
  have hstart : f 0 = P (L * (D * a : ℝ≥0)) := by simp [f, R, geometricRadius]
  rw [hstart, sub_zero] at he
  exact (show S.card ≤ _ by exact_mod_cast he).trans (Nat.floor_mono
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _)) hδ.le))

end Metric
