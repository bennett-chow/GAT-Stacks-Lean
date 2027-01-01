/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Endpoint bounds from a time average and one-sided derivative control -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory

namespace RicciFlow.Analysis.Calculus

/-- An upper derivative bound controls the terminal value by the preceding
time average and the total nonnegative source. -/
theorem right_endpoint_le_average_add_integral
    {a b : ℝ} {g φ : ℝ → ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ g t)
    (hφ : ContinuousOn φ (Icc a b)) (hφpos : ∀ t ∈ Icc a b, 0 ≤ φ t)
    (hle : ∀ t ∈ Ioo a b, deriv g t ≤ φ t) :
    g b ≤ (∫ t in a..b, g t) / (b - a) + ∫ t in a..b, φ t := by
  have hpoint (s : ℝ) (hs : s ∈ Icc a b) : g b ≤ g s + ∫ t in a..b, φ t := by
    have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1 le_rfl
    have hsubo : Ioo s b ⊆ Ioo a b := fun _ ht => ⟨hs.1.trans_lt ht.1, ht.2⟩
    have hc := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hs.2 (hg.mono hsub)
      (fun t ht => (hd t (hsubo ht)).hasDerivAt.hasDerivWithinAt)
      (hφ.mono hsub).integrableOn_Icc (fun t ht => hle t (hsubo ht))
    have hi := intervalIntegral.integral_mono_interval hs.1 hs.2 le_rfl
      (show 0 ≤ᵐ[volume.restrict (Ioc a b)] φ from by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hφpos t (Ioc_subset_Icc_self ht))
      (hφ.intervalIntegrable_of_Icc hab.le)
    linarith only [hc, hi]
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => g b) volume a b)
    ((hg.intervalIntegrable_of_Icc hab.le).add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_const,
    intervalIntegral.integral_add (hg.intervalIntegrable_of_Icc hab.le) intervalIntegrable_const,
    intervalIntegral.integral_const] at hi
  simp only [smul_eq_mul] at hi
  apply sub_le_iff_le_add.mp
  apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
  nlinarith only [hi]

/-- A lower derivative bound controls the initial value by the following
time average and the total nonnegative source. -/
theorem left_endpoint_le_average_add_integral
    {a b : ℝ} {g φ : ℝ → ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ g t)
    (hφ : ContinuousOn φ (Icc a b)) (hφpos : ∀ t ∈ Icc a b, 0 ≤ φ t)
    (hle : ∀ t ∈ Ioo a b, -deriv g t ≤ φ t) :
    g a ≤ (∫ t in a..b, g t) / (b - a) + ∫ t in a..b, φ t := by
  have hpoint (s : ℝ) (hs : s ∈ Icc a b) : g a ≤ g s + ∫ t in a..b, φ t := by
    have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2
    have hsubo : Ioo a s ⊆ Ioo a b := fun _ ht => ⟨ht.1, ht.2.trans_le hs.2⟩
    have hc := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hs.1 (hg.neg.mono hsub)
      (fun t ht => (hd t (hsubo ht)).hasDerivAt.neg.hasDerivWithinAt)
      (hφ.mono hsub).integrableOn_Icc (fun t ht => hle t (hsubo ht))
    have hi := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (show 0 ≤ᵐ[volume.restrict (Ioc a b)] φ from by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hφpos t (Ioc_subset_Icc_self ht))
      (hφ.intervalIntegrable_of_Icc hab.le)
    simp only [Pi.neg_apply] at hc
    linarith only [hc, hi]
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => g a) volume a b)
    ((hg.intervalIntegrable_of_Icc hab.le).add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_const,
    intervalIntegral.integral_add (hg.intervalIntegrable_of_Icc hab.le) intervalIntegrable_const,
    intervalIntegral.integral_const] at hi
  simp only [smul_eq_mul] at hi
  apply sub_le_iff_le_add.mp
  apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
  nlinarith only [hi]

end RicciFlow.Analysis.Calculus
