/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSlopeMeasurableGluing
import CheegerColdingNaber.Analysis.Sobolev.MinimalRelaxedSlope
import Mathlib.MeasureTheory.Function.LpOrder

/-! Pointwise leastness of the norm-minimal relaxed slope, via measurable gluing. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- The pointwise minimum of two relaxed slopes is again a relaxed slope. -/
theorem IsRelaxedSlope.inf {f g h : Lp ℝ 2 μ}
    (hfg : IsRelaxedSlope μ f g) (hfh : IsRelaxedSlope μ f h) :
    IsRelaxedSlope μ f (g ⊓ h) := by
  let s : Set X := {x | g x ≤ h x}
  have hs : MeasurableSet s := measurableSet_le (Lp.stronglyMeasurable g).measurable
    (Lp.stronglyMeasurable h).measurable
  apply hfg.piecewise hfh hs (g ⊓ h)
  filter_upwards [Lp.coeFn_inf g h] with x hx
  rw [hx]
  change min (g x) (h x) = s.indicator g x + sᶜ.indicator h x
  by_cases hmem : g x ≤ h x
  · simp [s, hmem]
  · simp [s, hmem, min_eq_right (le_of_lt (lt_of_not_ge hmem))]

/-- A norm-minimal relaxed slope is least in the canonical almost-everywhere
order on L2. This is a consequence of measurable gluing, not of convexity alone. -/
theorem IsMinimalRelaxedSlope.le {f g h : Lp ℝ 2 μ}
    (hg : IsMinimalRelaxedSlope μ f g) (hh : IsRelaxedSlope μ f h) : g ≤ h := by
  have hrel := hg.1.inf hh
  have hnorm : ‖g ⊓ h‖ ≤ ‖g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_inf g h, hg.1.ae_nonneg, hh.ae_nonneg] with x hx hgx hhx
    rw [hx]
    change ‖min (g x) (h x)‖ ≤ ‖g x‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (le_min hgx hhx), abs_of_nonneg hgx]
    exact min_le_left _ _
  have hm : IsMinimalRelaxedSlope μ f (g ⊓ h) :=
    ⟨hrel, fun k hk => hnorm.trans (hg.2 k hk)⟩
  let f₀ : relaxedSlopeDomain μ := ⟨f, ⟨g, hg.1⟩⟩
  have heq : g ⊓ h = g :=
    (hm.eq_minimalRelaxedSlope (f := f₀)).trans (hg.eq_minimalRelaxedSlope (f := f₀)).symm
  rw [← heq]
  exact inf_le_right

/-- The least-slope inequality holds almost everywhere for actual representatives. -/
theorem IsMinimalRelaxedSlope.ae_le {f g h : Lp ℝ 2 μ}
    (hg : IsMinimalRelaxedSlope μ f g) (hh : IsRelaxedSlope μ f h) :
    ∀ᵐ x ∂μ, g x ≤ h x := (Lp.coeFn_le g h).mpr (hg.le hh)

/-- On compact finite Borel spaces, norm minimality is equivalent to pointwise
leastness among all relaxed slopes. -/
theorem isMinimalRelaxedSlope_iff_ae_le (f g : Lp ℝ 2 μ) :
    IsMinimalRelaxedSlope μ f g ↔ IsRelaxedSlope μ f g ∧
      ∀ h, IsRelaxedSlope μ f h → ∀ᵐ x ∂μ, g x ≤ h x := by
  constructor
  · exact fun hg => ⟨hg.1, fun _ hh => hg.ae_le hh⟩
  · rintro ⟨hfg, hleast⟩
    refine ⟨hfg, ?_⟩
    intro h hh
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hfg.ae_nonneg, hh.ae_nonneg, hleast h hh] with x hx hy hxy
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg hy] using hxy
end MeasureTheory
