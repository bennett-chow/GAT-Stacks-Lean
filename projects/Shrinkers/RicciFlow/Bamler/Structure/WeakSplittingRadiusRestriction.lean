/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingMonotonicity

/-! # Restricting the radius of a weak splitting map

This makes the tolerance loss explicit when passing from the radius
sqrt(2) construction to radius one in Bamler III, `Cl_case_all_ti_close`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Restrict a weak map to a smaller positive radius, paying the squared
radius ratio in its tolerance. The same coordinate functions are retained.
No kernel equation, metric-family regularity or Ricci equation is required. -/
theorem IsWeakSplittingMap.restrict_radius
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T δ ε r R : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (h : IsWeakSplittingMap g K T δ R p y) (hδ : 0 < δ)
    (hr : 0 < r) (hrR : r ≤ R) (hbudget : δ * R ^ 2 ≤ ε * r ^ 2) :
    IsWeakSplittingMap g K T ε r p y := by
  have hR : 0 < R := hr.trans_le hrR
  have hsquares : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.le hrR 2
  have hδε : δ ≤ ε := (mul_le_mul_iff_left₀ (sq_pos_of_pos hr)).mp
    ((mul_le_mul_of_nonneg_left hsquares hδ.le).trans hbudget)
  have hsub : Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆
      Icc (splittingStart T δ R) (splittingEnd T δ R) := by
    apply Icc_subset_Icc
    · exact sub_le_sub_left (mul_le_mul (inv_anti₀ hδ hδε) hsquares
        (sq_nonneg _) (inv_nonneg.mpr hδ.le)) T
    · exact sub_le_sub_left hbudget T
  have hq : 1 ≤ R / r := (le_div_iff₀ hr).mpr (by simpa only [one_mul] using hrR)
  have hq₀ : 0 ≤ R / r := zero_le_one.trans hq
  have hgram : (R / r) ^ 2 * δ ≤ ε := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hr)).mp
    calc
      ((R / r) ^ 2 * δ) * r ^ 2 = δ * ((R / r) ^ 2 * r ^ 2) := by ring
      _ = δ * R ^ 2 := by rw [← mul_pow, div_mul_cancel₀ _ hr.ne']
      _ ≤ ε * r ^ 2 := hbudget
  have hheat : (R / r) * δ ≤ ε := by
    have hqq : R / r ≤ (R / r) ^ 2 := by
      simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hq hq₀
    exact (mul_le_mul_of_nonneg_right hqq hδ.le).trans hgram
  have hcancel : (R / r) * R⁻¹ = r⁻¹ := by
    rw [div_eq_mul_inv, mul_assoc, mul_comm r⁻¹ R⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hR.ne', one_mul]
  have hc₁ : ENNReal.ofReal r⁻¹ = ENNReal.ofReal (R / r) * ENNReal.ofReal R⁻¹ := by
    rw [← ENNReal.ofReal_mul hq₀, hcancel]
  have hc₂ : ENNReal.ofReal (r⁻¹ ^ 2) =
      ENNReal.ofReal ((R / r) ^ 2) * ENNReal.ofReal (R⁻¹ ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, hcancel]
  refine ⟨fun i => (h.smooth i).mono (prod_mono hsub Subset.rfl), ?_, ?_⟩
  · intro i
    calc
      splittingHeatError g K T ε r p (y i) ≤
          ENNReal.ofReal (R / r) * splittingHeatError g K T δ R p (y i) := by
        rw [splittingHeatError_eq_lintegral_deriv, splittingHeatError_eq_lintegral_deriv,
          hc₁, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right (lintegral_mono_set hsub) _) _
      _ ≤ ENNReal.ofReal (R / r) * ENNReal.ofReal δ := mul_le_mul_right (h.heat i) _
      _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul hq₀]
        exact ENNReal.ofReal_le_ofReal hheat
  · intro i j
    calc
      splittingGramError g K T ε r p y i j ≤
          ENNReal.ofReal ((R / r) ^ 2) * splittingGramError g K T δ R p y i j := by
        unfold splittingGramError
        rw [hc₂, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right (lintegral_mono_set hsub) _) _
      _ ≤ ENNReal.ofReal ((R / r) ^ 2) * ENNReal.ofReal δ := mul_le_mul_right (h.gram i j) _
      _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hgram

end RicciFlow.Bamler.Structure
