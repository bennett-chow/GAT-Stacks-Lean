/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSlopeComposition

/-! Uniformly bounded recovery for essentially bounded relaxed functions. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- An essentially bounded relaxed function has actual recovery functions
with exactly the same bound, and the same strong limiting slope majorant.
This uses no finite-measure or compactness assumption. -/
theorem IsRelaxedSlope.exists_bounded_recovery {μ : Measure X} {f g : Lp ℝ 2 μ}
    (hfg : IsRelaxedSlope μ f g) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ x ∂μ, |f x| ≤ M) :
    ∃ a b : ℕ → Lp ℝ 2 μ, ∃ F : ℕ → X → ℝ, ∃ A : ℕ → ℝ≥0,
      (∀ n, LipschitzWith (A n) (F n)) ∧ (∀ n x, |F n x| ≤ M) ∧
      (∀ n, F n =ᵐ[μ] a n) ∧
      (∀ n, ∀ᵐ x ∂μ, (pointwiseLipschitz (F n) x).toReal ≤ b n x) ∧
      Tendsto a atTop (𝓝 f) ∧ Tendsto b atTop (𝓝 g) := by
  let χ (t : ℝ) := max (-M) (min M t)
  have hχ : LipschitzWith 1 χ :=
    (LipschitzWith.id.const_min M).const_max (-M)
  have hχ0 : χ 0 = 0 := by simp only [χ, min_eq_right hM, max_eq_right (neg_nonpos.mpr hM)]
  have hχM (t : ℝ) : |χ t| ≤ M := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hχf : hχ.compLp hχ0 f = f := by
    apply Lp.ext
    filter_upwards [hχ.coeFn_compLp hχ0 f, hbound] with x hx hb
    rw [hx]
    simp only [Function.comp_apply, χ, min_eq_right (abs_le.mp hb).2,
      max_eq_right (abs_le.mp hb).1]
  obtain ⟨a, b, F, A, hF, hFa, hFb, ha, hb⟩ :=
    (isRelaxedSlope_iff_exists_sequence μ f g).mp hfg
  refine ⟨fun n => hχ.compLp hχ0 (a n), b, fun n => χ ∘ F n, A,
    fun n => by simpa only [one_mul] using hχ.comp (hF n), fun n x => hχM _, ?_, ?_, ?_, hb⟩
  · intro n
    filter_upwards [hχ.coeFn_compLp hχ0 (a n), hFa n] with x hx hy
    simpa only [Function.comp_apply, hy] using hx.symm
  · intro n
    filter_upwards [hFb n] with x hx
    have hs := ENNReal.toReal_mono
      (show (1 : ℝ≥0∞) * pointwiseLipschitz (F n) x ≠ ∞ by
        simpa only [one_mul] using
          ne_of_lt (((hF n).pointwiseLipschitz_le x).trans_lt ENNReal.coe_lt_top))
      (hχ.pointwiseLipschitz_comp_le (F n) x)
    simp only [one_mul] at hs
    exact hs.trans hx
  · rw [← hχf]
    exact (hχ.continuous_compLp hχ0).continuousAt.tendsto.comp ha
end MeasureTheory
