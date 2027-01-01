/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.AffineInterpolation

/-! Integrated second derivatives bound the first-order Taylor remainder. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace RicciFlow.Analysis.Estimates

/-- The first-order remainder is controlled by the actual integrated second
derivative on the interval, with its length as the only scale factor. -/
theorem enorm_sub_taylor_one_le_lintegral_deriv2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Icc a b, ContDiffAt ℝ 2 f s) :
    ‖f b - f a - (b - a) • deriv f a‖ₑ ≤
      ENNReal.ofReal (b - a) * ∫⁻ s in Icc a b, ‖deriv (deriv f) s‖ₑ := by
  let K := ∫⁻ s in Icc a b, ‖deriv (deriv f) s‖ₑ
  have hd (s : ℝ) (hs : s ∈ Icc a b) : ‖deriv f s - deriv f a‖ₑ ≤ K := by
    have hreg : ContDiffOn ℝ 1 (deriv f) (Icc a s) := by
      intro x hx
      exact ((hf x ⟨hx.1, hx.2.trans hs.2⟩).derivWithin (by norm_num)).contDiffWithinAt
    exact (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hreg hs.1).trans
      (lintegral_mono_set (Icc_subset_Icc le_rfl hs.2))
  let G := fun s => f s - f a - (s - a) • deriv f a
  have hGa : G a = 0 := by simp [G]
  have hGd (s : ℝ) (hs : s ∈ Icc a b) : deriv G s = deriv f s - deriv f a := by
    have hf' := (hf s hs).differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
    simpa [G, Pi.sub_def] using
      ((hf'.hasDerivAt.sub_const (f a)).sub
        (((hasDerivAt_id s).sub_const a).smul_const (deriv f a))).deriv
  have hreg : ContDiffOn ℝ 1 G (Icc a b) := by
    intro x hx
    have hfx := (hf x hx).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
    exact ((hfx.sub contDiffAt_const).sub
      ((contDiffAt_id.sub contDiffAt_const).smul contDiffAt_const)).contDiffWithinAt
  have h := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hreg hab
  rw [hGa, sub_zero] at h
  calc
    ‖f b - f a - (b - a) • deriv f a‖ₑ ≤ ∫⁻ s in Icc a b, ‖deriv G s‖ₑ := h
    _ ≤ ∫⁻ _ in Icc a b, K := by
      apply setLIntegral_mono' measurableSet_Icc
      intro s hs
      rw [hGd s hs]
      exact hd s hs
    _ = _ := by rw [setLIntegral_const, Real.volume_Icc, mul_comm]

end RicciFlow.Analysis.Estimates
