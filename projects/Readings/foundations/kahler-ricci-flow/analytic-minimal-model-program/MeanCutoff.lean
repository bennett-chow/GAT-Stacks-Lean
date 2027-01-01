/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.BumpTaylor
import RicciFlow.Analysis.Elliptic.MeanMoments

/-! # A cutoff for the mean tests in an embedded chart -/

open MeasureTheory Metric Set
open scoped ContDiff

namespace Real

variable {Y E J A I : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  [T2Space Y] [OpensMeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
  {D : I → LeviMean Y} {core K O : Set Y}
  {z : Y → E} {center : J → Y} {chart : J → A → Y}

/-- A smooth coordinate cutoff, supported in K relative to O. Its
mean deficit is bounded by a single multiple of the scale. The offset
puts the lower plateau at -1. -/
theorem exists_mean_cutoff (cz : ContinuousOn z O)
    (sz : ∀ x ∈ O, ∀ i, center i = x → ContDiffAt ℝ ∞ (z ∘ chart i) 0)
    {B : ℝ} (hb : 0 ≤ B) (mom : ∀ i, (D i).carrier ⊆ O → (D i).HasMoments z B)
    {p : E} {r R : ℝ} (hr : 0 < r) (gap : r < R)
    (high : ∀ y ∈ core, z y ∈ closedBall p r)
    (low : ∀ y ∈ O, y ∉ K → R ≤ dist (z y) p) :
    ∃ (a : Y → ℝ) (C : ℝ), 0 ≤ C ∧ ContinuousOn a O ∧
      (∀ y ∈ O, SmoothInCharts center chart y a) ∧ (∀ y ∈ O, a y ≤ 1) ∧
      (∀ y ∈ core, a y = 1) ∧ (∀ y ∈ O, y ∉ K → a y = -1) ∧
      ∀ i, (D i).carrier ⊆ O →
        a (D i).center - (∫ y, a y ∂(D i).μ) ≤ C * (D i).scale := by
  let k : ContDiffBump p := ⟨r, R, hr, gap⟩
  have hk : ContDiff ℝ ∞ (k : E → ℝ) := k.contDiff
  obtain ⟨C, hc, lower⟩ := cutoff_support hk k.hasCompactSupport
  let f : E → ℝ := fun x => 2 * k x - 1
  have smooth : ContDiff ℝ ∞ f := (contDiff_const.mul hk).sub contDiff_const
  refine ⟨f ∘ z, C * B, mul_nonneg hc hb, smooth.continuous.comp_continuousOn cz,
    fun y hy i hi => smooth.contDiffAt.comp 0 (sz y hy i hi), ?_, ?_, ?_, ?_⟩
  · intro y _
    have bound : k (z y) ≤ 1 := k.le_one
    change 2 * k (z y) - 1 ≤ 1
    linarith
  · intro y hy
    have h : k (z y) = 1 := k.one_of_mem_closedBall (high y hy)
    simp only [Function.comp_apply, f, h]
    norm_num
  · intro y hy outside
    have h : k (z y) = 0 := k.zero_of_le_dist (low y hy outside)
    simp [f, h]
  · intro i hi
    exact (mom i hi).cost (cz.mono hi) smooth.continuous hc lower

end Real
