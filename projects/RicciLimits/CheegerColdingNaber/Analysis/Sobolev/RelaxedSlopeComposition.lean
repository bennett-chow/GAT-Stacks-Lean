/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSlope
import CheegerColdingNaber.Topology.MetricSpace.PointwiseLipschitzComposition

/-! Lipschitz contractions act on the actual relaxed-slope graph. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Postcomposition by a Lipschitz real function vanishing at zero takes a
relaxed slope to the corresponding constant multiple. No finite-measure
hypothesis is needed. -/
theorem IsRelaxedSlope.comp_lipschitz {μ : Measure X} {f g : Lp ℝ 2 μ}
    (hfg : IsRelaxedSlope μ f g) {ψ : ℝ → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hψ0 : ψ 0 = 0) :
    IsRelaxedSlope μ (hψ.compLp hψ0 f) ((K : ℝ) • g) := by
  obtain ⟨a, b, F, A, hF, hFa, hFb, ha, hb⟩ :=
    (isRelaxedSlope_iff_exists_sequence μ f g).mp hfg
  apply (isRelaxedSlope_iff_exists_sequence μ _ _).mpr
  refine ⟨fun i => hψ.compLp hψ0 (a i), fun i => (K : ℝ) • b i,
    fun i => ψ ∘ F i, fun i => K * A i, fun i => hψ.comp (hF i), ?_, ?_,
    (hψ.continuous_compLp hψ0).continuousAt.tendsto.comp ha, hb.const_smul (K : ℝ)⟩
  · intro i
    filter_upwards [hψ.coeFn_compLp hψ0 (a i), hFa i] with x hx hy
    simpa only [Function.comp_apply, hy] using hx.symm
  · intro i
    filter_upwards [hFb i, Lp.coeFn_smul (K : ℝ) (b i)] with x hx hy
    have hfin : pointwiseLipschitz (F i) x ≠ ∞ :=
      ne_of_lt ((hF i).pointwiseLipschitz_le x |>.trans_lt ENNReal.coe_lt_top)
    have hs := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin)
      (hψ.pointwiseLipschitz_comp_le (F i) x)
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal] at hs
    rw [hy]
    exact hs.trans (mul_le_mul_of_nonneg_left hx K.coe_nonneg)
end MeasureTheory
