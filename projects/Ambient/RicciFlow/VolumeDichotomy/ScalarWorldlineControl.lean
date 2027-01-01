/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! # Scalar control in both directions along a regular worldline

Integration of the scalar time-derivative estimate on an existing worldline
propagates scalar zeros and gives a uniform time of curvature control from
a bound on one slice. The argument also applies before rank is known.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Integrated form of |S'| ≤ C S². Regularizing the reciprocal lets either
endpoint have zero scalar curvature. -/
theorem scalar_worldline_variation {S : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hc : ContinuousOn S (Icc a b)) (hS : ∀ t ∈ Icc a b, 0 ≤ S t)
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ S t ∧ |deriv S t| ≤ C * (S t) ^ 2) :
    |S b - S a| ≤ C * (b - a) * S a * S b := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hbound (δ : ℝ) (hδ : 0 < δ) :
      |S b - S a| ≤ C * (b - a) * (S a + δ) * (S b + δ) := by
    let v := fun t => (S t + δ)⁻¹
    have hp (t : ℝ) (ht : t ∈ Icc a b) : 0 < S t + δ := by linarith [hS t ht]
    have hv : ContinuousOn v (Icc a b) := (hc.add continuousOn_const).inv₀
      (fun t ht => (hp t ht).ne')
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope v
      (fun t => -deriv S t / (S t + δ) ^ 2) hlt hv (fun t ht =>
        ((hd t ht).1.hasDerivAt.add_const δ).inv (hp t (Ioo_subset_Icc_self ht)).ne')
    have he' : |(v b - v a) / (b - a)| ≤ C := by
      rw [← he, abs_div, abs_neg, abs_of_nonneg (sq_nonneg (S t + δ))]
      apply (div_le_iff₀ (sq_pos_of_pos (hp t (Ioo_subset_Icc_self ht)))).mpr
      have hs := hS t (Ioo_subset_Icc_self ht)
      exact (hd t ht).2.trans (mul_le_mul_of_nonneg_left
        (by nlinarith [mul_nonneg hs hδ.le, sq_nonneg δ]) hC)
    rw [abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at he'
    have ha := hp a (left_mem_Icc.mpr hab)
    have hb := hp b (right_mem_Icc.mpr hab)
    have hid : v b - v a = (S a - S b) / ((S a + δ) * (S b + δ)) := by
      dsimp [v]
      field_simp
      ring
    rw [hid, abs_div, abs_of_pos (mul_pos ha hb), div_le_iff₀ (mul_pos ha hb),
      abs_sub_comm] at he'
    simpa only [mul_assoc] using he'
  have hlim : Tendsto (fun δ : ℝ => C * (b - a) * (S a + δ) * (S b + δ))
      (𝓝[>] 0) (𝓝 (C * (b - a) * S a * S b)) := by
    have h : Continuous (fun δ : ℝ => C * (b - a) * (S a + δ) * (S b + δ)) := by fun_prop
    simpa only [add_zero] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ using hbound δ hδ

theorem scalar_worldline_zero_iff {S : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hc : ContinuousOn S (Icc a b)) (hS : ∀ t ∈ Icc a b, 0 ≤ S t)
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ S t ∧ |deriv S t| ≤ C * (S t) ^ 2) :
    S a = 0 ↔ S b = 0 := by
  have h := scalar_worldline_variation hab hC hc hS hd
  constructor <;> intro hz <;> simpa [hz] using h

/-- Earlier points only need a forward worldline to the reference slice.
For later points this controls the image of that slice. -/
theorem scalar_worldline_doubling {S : ℝ → ℝ} {a b C K : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hc : ContinuousOn S (Icc a b)) (hS : ∀ t ∈ Icc a b, 0 ≤ S t)
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ S t ∧ |deriv S t| ≤ C * (S t) ^ 2)
    (hshort : C * (b - a) * K ≤ 1 / 2) :
    (S a ≤ K → S b ≤ 2 * K) ∧ (S b ≤ K → S a ≤ 2 * K) := by
  have h := abs_le.mp (scalar_worldline_variation hab hC hc hS hd)
  have hA := hS a (left_mem_Icc.mpr hab)
  have hB := hS b (right_mem_Icc.mpr hab)
  have hlen := mul_nonneg hC (sub_nonneg.mpr hab)
  constructor
  · intro ha
    have hh := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left ha hlen).trans hshort) hB
    linarith [h.2]
  · intro hb
    have hh := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hb hlen).trans hshort) hA
    nlinarith [h.1]

end RicciFlow.VolumeDichotomy
