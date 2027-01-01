/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockBounds

/-! # Past and future slopes at a positive restart -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Tangents to the earlier anchor and to half the remaining
lag have different consequences. Only the upper speed and
the lag times the full speed are uniform up to the endpoint. -/
def nativeDiscClockSpeedContract : Prop :=
  ∀ {X : Type*} (f v : ℝ → X → ℝ) (T s C d : ℝ),
    0 < s → s < T → 0 ≤ C → 0 ≤ d →
    (∀ t ∈ Ico (s / 2) T, ∀ x, |f t x| ≤ C) →
    (∀ t ∈ Ico s T, ∀ b ∈ Ico (s / 2) T, ∀ x,
      0 ≤ (b - t) * v t x + f t x - f b x + d * (b * Real.log (b / t) - (b - t))) →
    ∃ B : ℝ, 0 < B ∧
      (∀ t ∈ Ico s T, ∀ x, |f t x| ≤ B ∧ v t x ≤ B ∧ |(T - t) * v t x| ≤ B ∧
        |(T - t) * v t x + f t x| ≤ B) ∧
      ∀ b ∈ Ico s T, ∀ t ∈ Icc s b, ∀ x, |v t x| ≤ B + B / (T - b)

private lemma clock_log_cap {T s t b : ℝ} (hs : 0 < s)
    (ht : t ∈ Ico s T) (hb : b ∈ Ico (s / 2) T) :
    b * Real.log (b / t) - (b - t) ≤ T * (T / s) + T := by
  have ht₀ := hs.trans_le ht.1
  have hb₀ := (half_pos hs).trans_le hb.1
  have hq := div_le_div₀ (hb₀.trans hb.2).le hb.2.le hs ht.1
  have h₁ : Real.log (b / t) ≤ T / s := by
    linarith only [Real.log_le_sub_one_of_pos (div_pos hb₀ ht₀), hq]
  have h₂ := mul_le_mul h₁ hb.2.le hb₀.le (div_nonneg (hb₀.trans hb.2).le hs.le)
  linarith only [h₂, hb₀, ht.2]

private lemma proper_speed {B T t b v : ℝ} (hB : 0 < B)
    (ht : t ≤ b) (hb : b < T) (hu : v ≤ B) (hl : |(T - t) * v| ≤ B) :
    |v| ≤ B + B / (T - b) := by
  have hp := sub_pos.mpr (ht.trans_lt hb)
  have hq : 0 ≤ B / (T - b) := (div_pos hB (sub_pos.mpr hb)).le
  have hw : -v ≤ B / (T - t) := by
    rw [le_div_iff₀ hp]
    linarith only [(abs_le.mp hl).1]
  have hz := hw.trans (div_le_div_of_nonneg_left hB.le (sub_pos.mpr hb) (sub_le_sub_left ht T))
  exact abs_le.mpr ⟨by linarith only [hz, hB], by linarith only [hu, hq]⟩

/-- A fixed backward difference controls positive speed.
A forward difference over half the remaining time controls
negative speed after multiplication by that remaining time. -/
theorem native_disc_clock_speed : nativeDiscClockSpeedContract := by
  intro X f v T s C d hs hT hc hd hcap htan
  have ht₀ := hs.trans hT
  let H := 2 * C + d * (T * (T / s) + T)
  let U := H / (s / 2)
  let B := 1 + C + U + 2 * H + T * U
  have hH : 0 ≤ H := by unfold H; positivity
  have hU : 0 ≤ U := div_nonneg hH (half_pos hs).le
  have hTU := mul_nonneg ht₀.le hU
  have hB : 0 < B := by dsimp only [B]; linarith
  have hval (t) (ht : t ∈ Ico s T) (x) :
      |f t x| ≤ B ∧ v t x ≤ B ∧ |(T - t) * v t x| ≤ B ∧
        |(T - t) * v t x + f t x| ≤ B := by
    have hft := hcap t ⟨(half_lt_self hs).le.trans ht.1, ht.2⟩ x
    have aux (b) (hb : b ∈ Ico (s / 2) T) : (t - b) * v t x ≤ H := by
      dsimp only [H]
      linarith only [htan t ht b hb x, (abs_le.mp hft).2, (abs_le.mp (hcap b hb x)).1,
        mul_le_mul_of_nonneg_left (clock_log_cap hs ht hb) hd]
    have hupper : v t x ≤ U := by
      rcases le_total (v t x) 0 with h | h
      · exact h.trans hU
      apply (le_div_iff₀ (half_pos hs)).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (by linarith only [ht.1] : s / 2 ≤ t - s / 2)
        h).trans (aux _ ⟨le_rfl, (half_lt_self hs).trans hT⟩)
    have hdown := aux ((t + T) / 2) ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
    have hup : (T - t) * v t x ≤ T * U :=
      mul_le_mul_of_nonneg_left hupper (sub_nonneg.mpr ht.2.le) |>.trans
        (mul_le_mul_of_nonneg_right (sub_le_self T (hs.trans_le ht.1).le) hU)
    have hlag : |(T - t) * v t x| ≤ 2 * H + T * U := by
      rw [abs_le]
      constructor <;> linarith only [hdown, hup, hH, hTU]
    dsimp only [B]
    refine ⟨?_, ?_, ?_, (abs_add_le _ _).trans ?_⟩ <;>
      linarith only [hft, hupper, hlag, hU, hH, hTU, hc]
  refine ⟨B, hB, hval, ?_⟩
  intro b hb t ht x
  have hh := hval t ⟨ht.1, ht.2.trans_lt hb.2⟩ x
  exact proper_speed hB ht.2 hb.2 hh.2.1 hh.2.2.1

end DifferentialGeometry.PDE.RicciFlow
end
