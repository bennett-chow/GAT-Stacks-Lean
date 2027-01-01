/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! A second-derivative integral bounds the actual affine chord error. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff

namespace RicciFlow.Analysis.Estimates

/-- The actual second derivative controls deviation from the chord on the
unit interval, with no integrability hypothesis. -/
theorem enorm_sub_affineInterpolation_le_lintegral_deriv2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖f t - ((1 - t) • f 0 + t • f 1)‖ₑ ≤
      2 * ∫⁻ s in Icc (0 : ℝ) 1, ‖deriv (deriv f) s‖ₑ := by
  let K := ∫⁻ s in Icc (0 : ℝ) 1, ‖deriv (deriv f) s‖ₑ
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖deriv f s - deriv f 0‖ₑ ≤ K := by
    have hreg : ContDiffOn ℝ 1 (deriv f) (Icc (0 : ℝ) s) := by
      intro x hx
      exact ((hf x ⟨hx.1, hx.2.trans hs.2⟩).derivWithin (by norm_num)).contDiffWithinAt
    exact (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hreg hs.1).trans
      (lintegral_mono_set (Icc_subset_Icc le_rfl hs.2))
  let G := fun s => f s - f 0 - s • deriv f 0
  have hG0 : G 0 = 0 := by simp [G]
  have hGd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : deriv G s = deriv f s - deriv f 0 := by
    have hf' := (hf s hs).differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
    simpa [G, Pi.sub_def] using
      ((hf'.hasDerivAt.sub_const (f 0)).sub ((hasDerivAt_id s).smul_const (deriv f 0))).deriv
  have hGb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖G s‖ₑ ≤ K := by
    have hreg : ContDiffOn ℝ 1 G (Icc (0 : ℝ) s) := by
      intro x hx
      have hfx := (hf x ⟨hx.1, hx.2.trans hs.2⟩).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
      exact ((hfx.sub contDiffAt_const).sub (contDiffAt_id.smul contDiffAt_const)).contDiffWithinAt
    have h := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hreg hs.1
    rw [hG0, sub_zero] at h
    calc
      ‖G s‖ₑ ≤ ∫⁻ x in Icc (0 : ℝ) s, ‖deriv G x‖ₑ := h
      _ ≤ ∫⁻ _ in Icc (0 : ℝ) s, K := by
        apply setLIntegral_mono' measurableSet_Icc
        intro x hx
        rw [hGd x ⟨hx.1, hx.2.trans hs.2⟩]
        exact hd x ⟨hx.1, hx.2.trans hs.2⟩
      _ = K * ENNReal.ofReal s := by rw [setLIntegral_const, Real.volume_Icc, sub_zero]
      _ ≤ K := mul_le_of_le_one_right' (by exact_mod_cast hs.2)
  have hscale : ‖t • G 1‖ₑ ≤ K := by
    rw [enorm_smul]
    calc
      ‖t‖ₑ * ‖G 1‖ₑ ≤ 1 * K := mul_le_mul' (by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact ENNReal.ofReal_le_one.mpr ht.2) (hGb 1 ⟨zero_le_one, le_rfl⟩)
      _ = K := one_mul K
  have he : f t - ((1 - t) • f 0 + t • f 1) = G t - t • G 1 := by
    simp only [G, smul_sub, one_smul, sub_smul]
    module
  rw [he]
  exact enorm_sub_le.trans ((add_le_add (hGb t ht) hscale).trans_eq (two_mul K).symm)

end RicciFlow.Analysis.Estimates
