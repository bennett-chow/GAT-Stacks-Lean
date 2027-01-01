/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSlopeZeroSet
import CheegerColdingNaber.Analysis.Sobolev.PointwiseMinimalRelaxedSlope
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSlopeAlgebra

/-! Locality of minimal relaxed slopes on agreement sets. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- The minimal relaxed slope vanishes almost everywhere on its function's
zero set, including zero sets of positive measure. -/
theorem IsMinimalRelaxedSlope.ae_zero_on_zero_set {f g : Lp ℝ 2 μ}
    (hg : IsMinimalRelaxedSlope μ f g) : ∀ᵐ x ∂μ, f x = 0 → g x = 0 := by
  classical
  let s : Set X := {x | f x ≠ 0}
  have hs : MeasurableSet s :=
    ((Lp.stronglyMeasurable f).measurable (measurableSet_singleton 0)).compl
  have hzMem : MemLp (s.indicator g) 2 μ := (Lp.memLp g).indicator hs
  let z : Lp ℝ 2 μ := hzMem.toLp _
  have hz : z =ᵐ[μ] fun x => if f x = 0 then 0 else g x := by
    filter_upwards [hzMem.coeFn_toLp] with x hx
    rw [hx]
    by_cases hfx : f x = 0 <;> simp [s, hfx]
  have hrel := hg.1.erase_zero_set z hz
  filter_upwards [hg.ae_le hrel, hg.1.ae_nonneg, hz] with x hx hn hz'
  intro hfx
  have hz0 : z x = 0 := by simpa only [hfx, ite_true] using hz'
  exact le_antisymm (by simpa only [hz0] using hx) hn

/-- Minimal relaxed slopes of two functions agree almost everywhere on the
set where the functions agree. The assertion concerns their actual L2
representatives and does not assume either function is Lipschitz. -/
theorem IsMinimalRelaxedSlope.ae_eq_on_agreement {f g u v : Lp ℝ 2 μ}
    (hf : IsMinimalRelaxedSlope μ f g) (hu : IsMinimalRelaxedSlope μ u v) :
    ∀ᵐ x ∂μ, f x = u x → g x = v x := by
  have hneg : IsRelaxedSlope μ (-u) v := by
    simpa only [neg_one_smul, abs_neg, abs_one, one_smul] using hu.1.smul (-1)
  have hdiff : IsRelaxedSlope μ (f - u) (g + v) := by
    simpa only [sub_eq_add_neg] using hf.1.add hneg
  let d : relaxedSlopeDomain μ := ⟨f - u, ⟨g + v, hdiff⟩⟩
  let q := minimalRelaxedSlope μ d
  have hq := isMinimalRelaxedSlope_minimalRelaxedSlope μ d
  change IsMinimalRelaxedSlope μ (f - u) q at hq
  have hfg : IsRelaxedSlope μ f (q + v) := by
    simpa only [sub_add_cancel] using hq.1.add hu.1
  have hnegq : IsRelaxedSlope μ (-(f - u)) q := by
    simpa only [neg_one_smul, abs_neg, abs_one, one_smul] using hq.1.smul (-1)
  have huv : IsRelaxedSlope μ u (q + g) := by
    simpa only [neg_sub, sub_add_cancel] using hnegq.add hf.1
  filter_upwards [hf.ae_le hfg, hu.ae_le huv, hq.ae_zero_on_zero_set,
    Lp.coeFn_sub f u, Lp.coeFn_add q v, Lp.coeFn_add q g]
    with x h1 h2 h3 h4 h5 h6
  intro hx
  have hq0 : q x = 0 := h3 (by simp only [h4, Pi.sub_apply, hx, sub_self])
  simp only [h5, h6, Pi.add_apply, hq0, zero_add] at h1 h2
  exact le_antisymm h1 h2
end MeasureTheory
