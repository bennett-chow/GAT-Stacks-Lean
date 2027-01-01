/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the two moment estimates in the regular measure normalization.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace MMPCheck

/-- Fatou's lemma passes a uniform integral bound to the negative power.
At a zero of g, the real power is zero by convention, so only a lower
bound on the pointwise liminf is needed there. -/
theorem pole_limit {E : Type*} [MeasurableSpace E] {μ : Measure E} {g : E → ℝ}
    (hg : AEMeasurable g μ) (hp : ∀ᵐ x ∂μ, 0 ≤ g x) {a C : ℝ} (ha : 0 < a)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Integrable (fun z => (g z + ε) ^ (-a)) μ ∧
      ∫ z, (g z + ε) ^ (-a) ∂μ ≤ C) :
    Integrable (fun z => (g z) ^ (-a)) μ := by
  let F : ℝ → E → ℝ≥0∞ := fun ε z => ENNReal.ofReal ((g z + ε) ^ (-a))
  have hm (ε : ℝ) : AEMeasurable (F ε) μ :=
    ((hg.add_const ε).pow_const (-a)).ennreal_ofReal
  have hn : 0 ≤ᵐ[μ] (fun z => (g z) ^ (-a)) :=
    hp.mono fun _ hz => Real.rpow_nonneg hz _
  refine ⟨(hg.pow_const (-a)).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  calc
    (∫⁻ z, ENNReal.ofReal ((g z) ^ (-a)) ∂μ) ≤
        ∫⁻ z, liminf (fun ε => F ε z) (𝓝[>] (0 : ℝ)) ∂μ := by
      apply lintegral_mono
      intro z
      dsimp only
      by_cases hz : g z = 0
      · rw [hz, Real.zero_rpow (neg_ne_zero.mpr ha.ne'), ENNReal.ofReal_zero]
        exact bot_le
      have ht : Tendsto (fun ε : ℝ => g z + ε) (𝓝[>] 0) (𝓝 (g z + 0)) :=
        tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
      rw [add_zero] at ht
      exact (ENNReal.tendsto_ofReal (ht.rpow_const (p := -a) (.inl hz))).liminf_eq.ge
    _ ≤ liminf (fun ε => ∫⁻ z, F ε z ∂μ) (𝓝[>] (0 : ℝ)) := lintegral_liminf_le' hm
    _ ≤ ENNReal.ofReal C := by
      apply liminf_le_of_frequently_le'
      apply Eventually.frequently
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
      obtain ⟨hi, hb⟩ := h ε hε.1 hε.2
      have hn' : 0 ≤ᵐ[μ] (fun z => (g z + ε) ^ (-a)) :=
        hp.mono fun _ hz => Real.rpow_nonneg (add_nonneg hz hε.1.le) _
      exact (ofReal_integral_eq_lintegral_ofReal hi hn').symm.le.trans
        (ENNReal.ofReal_le_ofReal hb)
    _ < ∞ := ENNReal.ofReal_lt_top

end MMPCheck
end
