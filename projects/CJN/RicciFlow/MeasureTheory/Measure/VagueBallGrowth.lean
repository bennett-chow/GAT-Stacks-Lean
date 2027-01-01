/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Measure.CompactLocalization
import RicciFlow.MeasureTheory.Measure.WeakBallGrowth

/-! Moving-ball growth and atoms pass under convergence of nonnegative
compactly supported continuous tests. Compact localization supplies the finite
weak convergence used by the earlier comparison lemmas. All measures need
only be finite on compact sets. -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology CompactlySupported

namespace MeasureTheory
variable {X ι : Type*} [MetricSpace X] [ProperSpace X]
  [MeasurableSpace X] [BorelSpace X] {L : Filter ι} [NeBot L]
  {μ : Measure X} {μs : ι → Measure X}
  [IsFiniteMeasureOnCompacts μ] [∀ i, IsFiniteMeasureOnCompacts (μs i)]

/-- Admissible moving-ball bounds pass under convergence on compactly supported
continuous tests. Global finiteness or global weak convergence is not required. -/
theorem ball_bound_of_compactTest_tendsto
    (hμ : ∀ f : C_c(X, ℝ≥0), Tendsto (fun i => ∫⁻ x, f x ∂μs i) L
      (𝓝 (∫⁻ x, f x ∂μ)))
    {xs : ι → X} {x : X} (hx : Tendsto xs L (𝓝 x))
    {rs : ι → ℝ} {a : ℝ} (ha : Tendsto rs L (𝓝 a))
    (k : ℕ) (C : ℝ≥0) {R r : ℝ} (hr : 0 < r) (har : a ≤ r) (hrR : r < R)
    (hbound : ∀ i, ∀ s : ℝ, 0 < s → rs i ≤ s → s ≤ R →
      μs i (ball (xs i) s) ≤ (C : ℝ≥0∞) * ENNReal.ofReal s ^ k) :
    μ (ball x r) ≤ (C : ℝ≥0∞) * ENNReal.ofReal r ^ k := by
  obtain ⟨χ, hχ, -, hχle⟩ := exists_compactCutoff (isCompact_closedBall x r)
    isOpen_univ (subset_univ _)
  have hb := FiniteMeasure.ball_bound_of_tendsto_centers_and_radii
    (tendsto_compactLocalization hμ χ) hx ha k C hr har hrR (by
      intro i s hs hris hsR
      exact (compactLocalization_le (μs i) χ hχle _).trans (hbound i s hs hris hsR))
  rwa [compactLocalization_apply μ χ isOpen_ball.measurableSet
    (hχ.mono ball_subset_closedBall)] at hb

/-- Vanishing cutoffs give Hausdorff domination under local test convergence. -/
theorem restrict_le_hausdorffMeasure_of_compactTest_tendsto
    (hμ : ∀ f : C_c(X, ℝ≥0), Tendsto (fun i => ∫⁻ x, f x ∂μs i) L
      (𝓝 (∫⁻ x, f x ∂μ))) (k : ℕ) {S : Set X} (hS : MeasurableSet S)
    (C : ℝ≥0) (hC : 0 < C) {R : ℝ} (hR : 0 < R)
    (happrox : ∀ x ∈ S, ∃ (xs : ι → X) (rs : ι → ℝ),
      Tendsto xs L (𝓝 x) ∧ Tendsto rs L (𝓝 0) ∧
      ∀ i, ∀ s : ℝ, 0 < s → rs i ≤ s → s ≤ R →
        μs i (ball (xs i) s) ≤ (C : ℝ≥0∞) * ENNReal.ofReal s ^ k) :
    μ.restrict S ≤ (C : ℝ≥0∞) • (μH[(k : ℝ)]).restrict S := by
  apply restrict_le_hausdorffMeasure_of_ball_bound μ k hS C hC (half_pos hR)
  intro x hx r hr hrR
  obtain ⟨xs, rs, hxs, hrs, hb⟩ := happrox x hx
  exact ball_bound_of_compactTest_tendsto hμ hxs hrs k C hr hr.le
    (hrR.trans_lt (half_lt_self hR)) hb

/-- Converging atoms retain their lower mass under convergence on compact tests. -/
theorem le_singleton_of_compactTest_tendsto
    (hμ : ∀ f : C_c(X, ℝ≥0), Tendsto (fun i => ∫⁻ x, f x ∂μs i) L
      (𝓝 (∫⁻ x, f x ∂μ)))
    {xs : ι → X} {x : X} (hx : Tendsto xs L (𝓝 x))
    {ws : ι → ℝ≥0∞} {w : ℝ≥0∞} (hw : Tendsto ws L (𝓝 w))
    (hbound : ∀ᶠ i in L, ws i ≤ μs i {xs i}) : w ≤ μ {x} := by
  obtain ⟨χ, hχ, -, -⟩ := exists_compactCutoff (isCompact_closedBall x 1)
    isOpen_univ (subset_univ _)
  have hb : ∀ᶠ i in L, ws i ≤ (compactLocalization (μs i) χ : Measure X) {xs i} := by
    filter_upwards [hbound, hx.eventually (ball_mem_nhds x zero_lt_one)] with i hi hxi
    rwa [compactLocalization_apply (μs i) χ (measurableSet_singleton _) (by
      intro y hy
      rw [mem_singleton_iff.mp hy]
      exact hχ hxi.le)]
  have h := FiniteMeasure.le_singleton_of_tendsto_atoms
    (tendsto_compactLocalization hμ χ) hx hw hb
  rwa [compactLocalization_apply μ χ (measurableSet_singleton _) (by
    intro y hy
    rw [mem_singleton_iff.mp hy]
    exact hχ (mem_closedBall_self zero_le_one))] at h

end MeasureTheory
