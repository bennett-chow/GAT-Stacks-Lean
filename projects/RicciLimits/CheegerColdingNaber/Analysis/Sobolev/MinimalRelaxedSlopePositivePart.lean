/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.MinimalRelaxedSlopeLocality

/-! The exact minimal relaxed slope of the canonical positive part. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- The minimal relaxed slope of the positive part is the original minimal
slope on the positive set and zero on its complement. -/
theorem IsMinimalRelaxedSlope.posPart {f g : Lp ℝ 2 μ}
    (hf : IsMinimalRelaxedSlope μ f g) (z : Lp ℝ 2 μ)
    (hz : z =ᵐ[μ] fun x => if 0 < f x then g x else 0) :
    IsMinimalRelaxedSlope μ (Lp.posPart f) z := by
  have hpart : IsRelaxedSlope μ (Lp.posPart f) g := by
    simpa only [Lp.posPart, NNReal.coe_one, one_smul] using
      hf.1.comp_lipschitz Lp.lipschitzWith_pos_part (max_eq_right le_rfl)
  let d : relaxedSlopeDomain μ := ⟨Lp.posPart f, ⟨g, hpart⟩⟩
  let q := minimalRelaxedSlope μ d
  have hq := isMinimalRelaxedSlope_minimalRelaxedSlope μ d
  change IsMinimalRelaxedSlope μ (Lp.posPart f) q at hq
  have heq : q = z := by
    apply Lp.ext
    filter_upwards [hq.ae_eq_on_agreement hf, hq.ae_zero_on_zero_set,
      Lp.coeFn_posPart f, hz] with x hag hzero hp hz'
    rw [hz']
    by_cases hx : 0 < f x
    · rw [ite_eq_left hx]
      exact hag (by rw [hp, max_eq_left hx.le])
    · rw [ite_eq_right hx]
      exact hzero (by rw [hp, max_eq_right (le_of_not_gt hx)])
  exact heq ▸ hq
end MeasureTheory
