/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockConcavity

/-! # First-half control of the full potential interval -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Control the full terminal interval from its first half.
A single dilation handles the lower bound. Two tangent
comparisons at the midpoint handle the upper bound. -/
def nativeDiscClockBoundsContract : Prop :=
  ∀ {X : Type*} (f : ℝ → X → ℝ) (T s C d : ℝ),
    0 < s → s < T → 0 ≤ C → 0 ≤ d →
    let r := (T + s) / 2
    (∀ t ∈ Icc s r, ∀ x, |f t x| ≤ C) →
    (∀ b ∈ Ico r T, ∃ K : ℝ, ∀ t ∈ Icc s b, ∀ x, |f t x| ≤ K) →
    (∀ t ∈ Ico r T, ∀ x, (1 / 2 : ℝ) * f (2 * t - T) x ≤
      f t x + (3 * C / 2 + (t - r) * (d * Real.log 2))) →
    (∀ x, ∃ v : ℝ, ∀ t ∈ Ico s T,
      0 ≤ (t - r) * v + f r x - f t x + d * (t * Real.log (t / r) - (t - r))) →
    ∀ t ∈ Ico s T, ∀ x, |f t x| ≤ 3 * C + 2 * d * T

private lemma midpoint_log {r s T d t : ℝ} (hr : r = (T + s) / 2) (hs : 0 < s)
    (hst : s < T) (hd : 0 ≤ d) (ht : t ∈ Ico s T) :
    d * (t * Real.log (t / r) - (t - r)) ≤ d * T := by
  have ht' := hs.trans_le ht.1
  have hr' : 0 < r := by linarith
  have hq : t / r ≤ 2 := (div_le_iff₀ hr').mpr (by linarith [ht.2])
  have hl := Real.log_le_sub_one_of_pos (div_pos ht' hr')
  have hl' : Real.log (t / r) ≤ 1 := by linarith only [hl, hq]
  apply mul_le_mul_of_nonneg_left _ hd
  linarith only [hr, hst, mul_le_mul_of_nonneg_left hl' ht'.le]

private lemma midpoint_absorb (f : ℝ → ℝ) (T s C d r b : ℝ)
    (hs : 0 < s) (hst : s < T) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hr : r = (T + s) / 2) (hb : b ∈ Ico r T)
    (hfirst : ∀ t ∈ Icc s r, |f t| ≤ C)
    (hu : ∃ K : ℝ, ∀ t ∈ Icc s b, |f t| ≤ K)
    (hhalf : ∀ t ∈ Ico r T, (1 / 2 : ℝ) * f (2 * t - T) ≤
      f t + (3 * C / 2 + (t - r) * (d * Real.log 2))) :
    -(3 * C + 2 * d * T) ≤ f b := by
  have hsb : s ≤ b := by linarith [hb.1]
  let S := (fun t => -f t) '' Icc s b
  have hne : S.Nonempty := ⟨_, b, ⟨hsb, le_rfl⟩, rfl⟩
  obtain ⟨K, hK⟩ := hu
  have hbound : BddAbove S := by
    refine ⟨K, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (neg_le_abs _).trans (hK t ht)
  have hval (t) (ht : t ∈ Icc s b) : -f t ≤ sSup S :=
    le_csSup hbound ⟨t, ht, rfl⟩
  have hdt := mul_nonneg hd (hs.trans hst).le
  by_cases hc : sSup S ≤ C
  · linarith only [hc, hval b ⟨hsb, le_rfl⟩, hC, hdt]
  have hstep : sSup S ≤ sSup S / 2 + (3 * C / 2 + d * T) := by
    apply csSup_le hne
    rintro _ ⟨t, ht, rfl⟩
    rcases le_total t r with h | h
    · linarith only [(abs_le.mp (hfirst t ⟨ht.1, h⟩)).1, hc, hC, hdt]
    have htT := ht.2.trans_lt hb.2
    have hu' := hval (2 * t - T) ⟨by linarith, by linarith [ht.2]⟩
    have hl : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have he : (t - r) * (d * Real.log 2) ≤ d * T := by
      have h₁ := mul_le_mul_of_nonneg_left hl hd
      have h₂ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h)
      have h₃ := mul_le_mul_of_nonneg_left (show t - r ≤ T by linarith) hd
      linarith only [h₂, h₃]
    linarith only [hu', he, hhalf t ⟨h, htT⟩]
  linarith only [hstep, hval b ⟨hsb, le_rfl⟩]

/-- The same bound works for every proper endpoint.
The auxiliary proper cap disappears in the supremum estimate. -/
theorem native_disc_clock_bounds : nativeDiscClockBoundsContract := by
  intro X f T s C d hs hst hC hd r hfirst hu hhalf htan t ht x
  have hdt := mul_nonneg hd (hs.trans hst).le
  rcases le_total t r with h | h
  · linarith only [hfirst t ⟨ht.1, h⟩ x, hdt, hC]
  have hr : r = (T + s) / 2 := rfl
  have hsr : s ≤ r := by linarith
  obtain ⟨K, hK⟩ := hu t ⟨h, ht.2⟩
  refine abs_le.mpr ⟨midpoint_absorb (fun u => f u x) T s C d r t hs hst hC hd hr
    ⟨h, ht.2⟩ (fun u h' => hfirst u h' x) ⟨K, fun u h' => hK u h' x⟩
    (fun u h' => hhalf u h' x), ?_⟩
  obtain ⟨v, hv⟩ := htan x
  have h₀ : s ∈ Ico s T := ⟨le_rfl, hst⟩
  have h₁ := (abs_le.mp (hfirst r ⟨hsr, le_rfl⟩ x)).2
  have h₂ := (abs_le.mp (hfirst s ⟨le_rfl, hsr⟩ x)).1
  have h₃ : (r - s) * v ≤ 2 * C + d * T := by
    linarith only [h₁, h₂, hv s h₀, midpoint_log hr hs hst hd h₀]
  have h₄ : (t - r) * v ≤ 2 * C + d * T := by
    rcases le_total 0 v with hpos | hneg
    · exact (mul_le_mul_of_nonneg_right (by linarith [ht.2] : t - r ≤ r - s) hpos).trans h₃
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) hneg, hdt, hC]
  linarith only [h₁, h₄, hv t ht, midpoint_log hr hs hst hd ht]

end DifferentialGeometry.PDE.RicciFlow
end
