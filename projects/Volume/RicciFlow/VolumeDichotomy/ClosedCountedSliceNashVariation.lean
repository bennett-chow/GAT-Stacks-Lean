/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineBandEntropyShellComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Vanishing band variation from a counted cover of each individual shell -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- A uniform slice packing bound of order r sqrt(r) absorbs a cutoff gradient of order
1/r. The derivative and cover may vary with the earlier time and pole parameter. -/
theorem closedLine_band_entropy_equal_of_counted_slices
    {a b t₀ t₁ : ℝ} (hab : a ≤ b) (P : ℕ → ℝ → ℝ → ℝ) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (h₀ : Tendsto r atTop (𝓝 0))
    (S : ℕ → ℝ → ℝ → ℝ≥0∞) {C V A B : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hend : ∀ n, IntegrableOn (fun t => P n t a) (Icc t₀ t₁) ∧
      IntegrableOn (fun t => P n t b) (Icc t₀ t₁))
    (hvol : ∀ᶠ n in atTop, ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ q ∈ Icc a b,
      S n t q ≤ ENNReal.ofReal (V * r n * Real.sqrt (r n)))
    (hflux : ∀ᶠ n in atTop, ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ q ∈ Icc a b,
      ∃ v : ℝ, HasDerivAt (P n t) v q ∧ ‖v‖ₑ ≤ ENNReal.ofReal (C / r n) * S n t q)
    (ha : Tendsto (fun n => ∫ t in Icc t₀ t₁, P n t a) atTop (𝓝 A))
    (hb : Tendsto (fun n => ∫ t in Icc t₀ t₁, P n t b) atTop (𝓝 B)) : A = B := by
  have bound : ∀ᶠ n in atTop,
      |(∫ t in Icc t₀ t₁, P n t b) - ∫ t in Icc t₀ t₁, P n t a| ≤
        volume.real (Icc t₀ t₁) * (C * V * Real.sqrt (r n)) * (b-a) := by
    filter_upwards [hvol, hflux] with n hv hf
    have speed : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ q ∈ Icc a b,
        ∃ v : ℝ, HasDerivAt (P n t) v q ∧ |v| ≤ C * V * Real.sqrt (r n) := by
      filter_upwards [hv, hf] with t vol flux q hq
      obtain ⟨v, der, norm⟩ := flux q hq
      refine ⟨v, der, ?_⟩
      have cap := norm.trans (mul_le_mul_right (vol q hq) (ENNReal.ofReal (C / r n)))
      have cancel : C / r n * (V * r n * Real.sqrt (r n)) = C * V * Real.sqrt (r n) := by
        field_simp [(hr n).ne']
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (div_nonneg hC (hr n).le), cancel] at cap
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (mul_nonneg hC hV) (Real.sqrt_nonneg _))).mp cap
    have est := closedLine_time_band_pairing_change_le hab (P n) (fun _ => C * V * Real.sqrt (r n))
      (hend n).1 (hend n).2 (integrableOn_const isCompact_Icc.measure_ne_top) speed
    simpa only [setIntegral_const, smul_eq_mul] using est
  have zero : Tendsto (fun n => volume.real (Icc t₀ t₁) * (C * V * Real.sqrt (r n)) * (b-a))
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := volume.real (Icc t₀ t₁))).mul
      ((Real.continuous_sqrt.continuousAt.tendsto.comp h₀).const_mul (C * V))).mul_const (b-a)
  have van := abs_nonpos_iff.mp (le_of_tendsto_of_tendsto (hb.sub ha).abs zero bound)
  exact (sub_eq_zero.mp van).symm

end RicciFlow.VolumeDichotomy
