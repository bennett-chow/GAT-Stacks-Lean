/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeGapInterpolation
import Mathlib.Topology.MetricSpace.Bounded

/-! # Continuity of the canonical compact-gap interpolant -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Affine interpolation preserves an affine modulus around any point outside
the open gap. The two endpoint distances have their exact weighted average. -/
theorem timeGapAffine_modulus_bound (F : ℝ → ℝ) {t l s r A B : ℝ}
    (hls : l ≤ s) (hsr : s ≤ r) (hlr : l < r) (ht : t ≤ l ∨ r ≤ t)
    (hl : |F l - F t| ≤ A + B * |l - t|)
    (hr : |F r - F t| ≤ A + B * |r - t|) :
    |timeGapAffine F l r s - F t| ≤ A + B * |s - t| := by
  have hden : r - l ≠ 0 := ne_of_gt (sub_pos.mpr hlr)
  have heq : timeGapAffine F l r s - F t =
      ((r - s) * (F l - F t) + (s - l) * (F r - F t)) / (r - l) := by
    dsimp [timeGapAffine]
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos (sub_pos.mpr hlr)]
  apply (div_le_iff₀ (sub_pos.mpr hlr)).mpr
  calc
    |(r - s) * (F l - F t) + (s - l) * (F r - F t)| ≤
        |(r - s) * (F l - F t)| + |(s - l) * (F r - F t)| := abs_add_le _ _
    _ = (r - s) * |F l - F t| + (s - l) * |F r - F t| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hsr),
        abs_of_nonneg (sub_nonneg.mpr hls)]
    _ ≤ (r - s) * (A + B * |l - t|) + (s - l) * (A + B * |r - t|) :=
      add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hsr))
        (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hls))
    _ = (A + B * |s - t|) * (r - l) := by
      rcases ht with ht | ht
      · rw [abs_of_nonneg (sub_nonneg.mpr ht),
          abs_of_nonneg (sub_nonneg.mpr (ht.trans (hls.trans hsr))),
          abs_of_nonneg (sub_nonneg.mpr (ht.trans hls))]
        ring
      · rw [abs_of_nonpos (sub_nonpos.mpr ((hls.trans hsr).trans ht)),
          abs_of_nonpos (sub_nonpos.mpr ht),
          abs_of_nonpos (sub_nonpos.mpr (hsr.trans ht))]
        ring

/-- A modulus valid on the retained set remains valid at every interpolated
time in the full interval. -/
theorem timeGapInterpolate_modulus_bound {S : Set ℝ} (hS : IsCompact S)
    {F : ℝ → ℝ} {a b t A B : ℝ} (ha : a ∈ S) (hb : b ∈ S) (ht : t ∈ S)
    (hF : ∀ u ∈ S, |F u - F t| ≤ A + B * |u - t|)
    {s : ℝ} (hs : s ∈ Icc a b) :
    |timeGapInterpolate S F s - F t| ≤ A + B * |s - t| := by
  classical
  by_cases hsS : s ∈ S
  · simpa only [timeGapInterpolate_of_mem hsS] using hF s hsS
  obtain ⟨hlS, hrS, _, hls, hsr, _⟩ := timeGap_bracket hS ha hb hs
  obtain ⟨hls', hsr'⟩ := timeGap_strict_bracket hS ha hb hs hsS
  have hout : t ≤ timeGapLeft S s ∨ timeGapRight S s ≤ t := by
    by_cases htl : t ≤ timeGapLeft S s
    · exact Or.inl htl
    · right
      by_contra hrt
      exact (Set.disjoint_left.mp (timeGap_open_disjoint hS ha hb hs) ht)
        ⟨lt_of_not_ge htl, lt_of_not_ge hrt⟩
  simpa only [timeGapInterpolate, ite_eq_right hsS] using
    timeGapAffine_modulus_bound F hls hsr (hls'.trans hsr') hout (hF _ hlS) (hF _ hrS)

/-- A continuous function on a compact retained set has a continuous canonical
affine interpolation across all its gaps, including both interval endpoints. -/
theorem timeGapInterpolate_continuousOn {S : Set ℝ} (hS : IsCompact S)
    {F : ℝ → ℝ} {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hF : ContinuousOn F S) : ContinuousOn (timeGapInterpolate S F) (Icc a b) := by
  intro t ht
  by_cases htS : t ∈ S
  · apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hlocal⟩ := Metric.continuousWithinAt_iff.mp (hF t htS) (ε / 2)
      (half_pos hε)
    obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn
      (show ContinuousOn (fun u => F u - F t) S from hF.sub continuousOn_const)
    let C := (max B 0 + 1) / δ
    have hC : 0 < C := div_pos (by positivity) hδ
    have henvelope (u : ℝ) (hu : u ∈ S) :
        |F u - F t| ≤ ε / 2 + C * |u - t| := by
      by_cases hud : |u - t| < δ
      · have hh : |F u - F t| < ε / 2 := by
          simpa only [Real.dist_eq] using hlocal hu (by simpa only [Real.dist_eq] using hud)
        exact hh.le.trans (le_add_of_nonneg_right (mul_nonneg hC.le (abs_nonneg _)))
      · have hδu : δ ≤ |u - t| := le_of_not_gt hud
        have hbound : |F u - F t| ≤ B := by
          simpa only [Real.norm_eq_abs] using hB u hu
        have hBC : B ≤ C * δ := by
          dsimp [C]
          rw [div_mul_cancel₀ _ hδ.ne']
          exact (le_max_left B 0).trans (le_add_of_nonneg_right zero_le_one)
        exact hbound.trans (hBC.trans ((mul_le_mul_of_nonneg_left hδu hC.le).trans
          (le_add_of_nonneg_left (half_pos hε).le)))
    refine ⟨ε / (2 * C), div_pos hε (mul_pos zero_lt_two hC), ?_⟩
    intro s hs hst
    have hst' : |s - t| < ε / (2 * C) := by simpa only [Real.dist_eq] using hst
    have hsmall : C * |s - t| < ε / 2 := by
      apply (lt_div_iff₀ zero_lt_two).mpr
      have hh := (lt_div_iff₀ (mul_pos zero_lt_two hC)).mp hst'
      nlinarith
    have hbound := timeGapInterpolate_modulus_bound hS ha hb htS henvelope hs
    rw [timeGapInterpolate_of_mem htS, Real.dist_eq]
    exact hbound.trans_lt (by linarith)
  · obtain ⟨hlS, hrS, _, _, _, _⟩ := timeGap_bracket hS ha hb ht
    obtain ⟨hlt, htr⟩ := timeGap_strict_bracket hS ha hb ht htS
    exact (timeGapInterpolate_hasDerivAt_gap hS hlS hrS
      (timeGap_open_disjoint hS ha hb ht) ⟨hlt, htr⟩).continuousAt.continuousWithinAt

end RicciFlow.VolumeDichotomy
