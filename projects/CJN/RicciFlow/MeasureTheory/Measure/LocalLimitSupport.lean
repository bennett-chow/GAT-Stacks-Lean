/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Measure.CompactLocalization
import RicciFlow.MeasureTheory.Measure.WeakBallGrowth
import Mathlib.MeasureTheory.Measure.Support
import RicciFlow.Metric.LocalSetSeparation

/-! Support under convergence on compactly supported continuous tests.
Local separation derives the correct interior support statement. -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology CompactlySupported

namespace MeasureTheory
variable {X ι : Type*} [MetricSpace X] [ProperSpace X]
  [MeasurableSpace X] [BorelSpace X] {L : Filter ι} [NeBot L]
  {μ : Measure X} {μs : ι → Measure X}
  [IsFiniteMeasureOnCompacts μ] [∀ i, IsFiniteMeasureOnCompacts (μs i)]

/-- An eventually empty-mass ball retains zero mass under convergence on compact tests. -/
theorem measure_ball_eq_zero_of_compactTest_tendsto
    (hμ : ∀ f : C_c(X, ℝ≥0), Tendsto (fun i => ∫⁻ x, f x ∂μs i) L
      (𝓝 (∫⁻ x, f x ∂μ))) {x : X} {r : ℝ}
    (hzero : ∀ᶠ i in L, μs i (ball x r) = 0) : μ (ball x r) = 0 := by
  obtain ⟨χ, hχ, -, hχle⟩ := exists_compactCutoff (isCompact_closedBall x r)
    isOpen_univ (subset_univ _)
  have h := FiniteMeasure.measure_open_le_of_eventually_le
    (tendsto_compactLocalization hμ χ) isOpen_ball (by
      filter_upwards [hzero] with i hi
      exact (compactLocalization_le (μs i) χ hχle (ball x r)).trans_eq hi)
  rw [compactLocalization_apply μ χ isOpen_ball.measurableSet
    (hχ.mono ball_subset_closedBall)] at h
  exact le_antisymm h bot_le

/-- Local eventual absence of approximating mass excludes mass from any set in the limit. -/
theorem measure_eq_zero_of_compactTest_tendsto_of_eventually_avoids
    (hμ : ∀ f : C_c(X, ℝ≥0), Tendsto (fun i => ∫⁻ x, f x ∂μs i) L
      (𝓝 (∫⁻ x, f x ∂μ))) {S : Set X}
    (havoid : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in L, μs i (ball x r) = 0) :
    μ S = 0 := by
  apply measure_mono_null (t := μ.supportᶜ) ?_ Measure.measure_compl_support
  intro x hx
  obtain ⟨r, hr, hz⟩ := havoid x hx
  exact Measure.notMem_support_iff_exists.mpr
    ⟨ball x r, ball_mem_nhds x hr, measure_ball_eq_zero_of_compactTest_tendsto hμ hz⟩

/-- Local separation from the approximating supports excludes limiting mass.
The set being tested can be an interior complement, so no outer-boundary mass
is silently discarded. -/
theorem measure_eq_zero_of_compactTest_tendsto_of_separated_supports
    (hμ : ∀ f : C_c(X, ℝ≥0), Tendsto (fun i => ∫⁻ x, f x ∂μs i) L
      (𝓝 (∫⁻ x, f x ∂μ))) {S : Set X} {Cs : ι → Set X}
    (hsupport : ∀ i, μs i (Cs i)ᶜ = 0)
    (hsep : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in L, Disjoint (ball x r) (Cs i)) :
    μ S = 0 := by
  apply measure_eq_zero_of_compactTest_tendsto_of_eventually_avoids hμ
  intro x hx
  obtain ⟨r, hr, hd⟩ := hsep x hx
  refine ⟨r, hr, ?_⟩
  filter_upwards [hd] with i hi
  exact measure_mono_null hi.subset_compl_right (hsupport i)

/-- Compact-test convergence and local approximation of supports imply the
correct interior support statement for the limiting measure. -/
theorem measure_diff_eq_zero_of_compactTest_tendsto_of_local_approximation
    (hμ : ∀ f : C_c(X, ℝ≥0), Tendsto (fun i => ∫⁻ x, f x ∂μs i) L
      (𝓝 (∫⁻ x, f x ∂μ))) {U C : Set X} {Cs : ι → Set X}
    (hUC : IsOpen (U \ C)) (hsupport : ∀ i, μs i (Cs i)ᶜ = 0)
    (happrox : ∀ K : Set X, IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in L, ∀ y ∈ Cs i ∩ K, ∃ z ∈ C, dist y z < ε) :
    μ (U \ C) = 0 := by
  exact measure_eq_zero_of_compactTest_tendsto_of_separated_supports hμ hsupport
    (Metric.eventually_disjoint_ball_of_local_compact_approximation hUC happrox)

end MeasureTheory
