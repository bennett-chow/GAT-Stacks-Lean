/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.DyadicCover

/-! # Tubes for a capped and rescaled interior radius -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal Manifold ContDiff
namespace DifferentialGeometry.RegularityScale
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def cappedInteriorRadius (ρ : M → ℝ≥0∞) (a : ℝ) (x : M) := min 1 (ρ x) / ENNReal.ofReal a

theorem tube_bound_cappedInteriorRadius [MeasurableSpace M] (g : SmoothRiemannianMetric I M)
    (μ : Measure M) (U : Set M) (ρ : M → ℝ≥0∞) {a s : ℝ} (ha : 1 ≤ a) (hs : 0 ≤ s)
    (A V : ℝ≥0∞) (hV : μ (riemannianTube g 1 U) ≤ V)
    (hT : ∀ t : ℝ, 0 < t → t ≤ 1 → μ (riemannianTube g t (U ∩ {x | ρ x ≤ ENNReal.ofReal t})) ≤
      A * ENNReal.ofReal (t ^ s)) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    μ (riemannianTube g r (U ∩ {x | cappedInteriorRadius ρ a x ≤ ENNReal.ofReal r})) ≤
      (max A V * ENNReal.ofReal (a ^ s)) * ENNReal.ofReal (r ^ s) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hpos : 0 < a * r := mul_pos ha0 hr
  have hra : r ≤ a * r := by nlinarith [mul_le_mul_of_nonneg_right ha hr.le]
  rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha0.le _),
    ← Real.mul_rpow ha0.le hr.le]
  by_cases hsmall : a * r < 1
  · apply (measure_mono ?_).trans (le_trans (hT (a * r) hpos hsmall.le)
      (mul_le_mul' (le_max_left A V) le_rfl))
    rintro y ⟨x, ⟨hx, hρ⟩, hy⟩
    have hm := (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr ha0).ne' ENNReal.ofReal_ne_top).mp hρ
    rw [← ENNReal.ofReal_mul hr.le, mul_comm r a] at hm
    have hlt : ENNReal.ofReal (a * r) < 1 := by
      simpa only [← ENNReal.ofReal_one] using
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hsmall
    have hh : ρ x ≤ ENNReal.ofReal (a * r) := by
      by_contra! hbad
      exact (not_lt_of_ge hm) (lt_min hlt hbad)
    exact ⟨x, ⟨hx, hh⟩, lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal hra)⟩
  · have hm : μ (riemannianTube g r (U ∩ {x | cappedInteriorRadius ρ a x ≤ ENNReal.ofReal r})) ≤
        μ (riemannianTube g 1 U) := by
      apply measure_mono
      rintro y ⟨x, ⟨hx, _⟩, hy⟩
      exact ⟨x, hx, lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal hr1)⟩
    have ht : 1 ≤ ENNReal.ofReal ((a * r) ^ s) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (le_of_not_gt hsmall) hs)
    exact (hm.trans hV).trans ((le_max_right A V).trans
      (by simpa using mul_le_mul' (le_rfl : max A V ≤ max A V) ht))

end DifferentialGeometry.RegularityScale
