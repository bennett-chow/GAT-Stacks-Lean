/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Metric.ScalarDistanceRecovery

/-!
# Physical clocks and limits of selected-step coefficients

Square-root clocks give the actual positive shrinking curve steps.
Selected-step bounds are closed under converging upper coefficients,
allowing different selected sequences at different tolerances.
No metric derivative or distance-quotient limit is assumed.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Metric
/-- A square-root clock budget controls selected steps of the corresponding physical length. -/
theorem hasSelectedStepBound_of_eventual_sqrt_clock_budget
    {Z : Type*} [PseudoMetricSpace Z] (γ : ℝ → Z) (a : ℝ)
    {τ : ℕ → ℝ} {L B : ℝ} (hτ : Tendsto τ atTop (nhds 0))
    (hpos : ∀ᶠ i in atTop, 0 < τ i) (hL : 0 < L)
    (hbound : ∀ η > 0, ∀ᶠ i in atTop,
      dist (γ a) (γ (a + L * Real.sqrt (τ i))) / Real.sqrt (τ i) ≤ B + η) :
    HasSelectedStepBound γ a (B / L) := by
  intro δ hδ
  let t := fun i => L * Real.sqrt (τ i)
  have ht : Tendsto t atTop (nhds 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using hτ.sqrt.const_mul L
  have htpos : ∀ᶠ i in atTop, 0 < t i :=
    hpos.mono fun i hi => mul_pos hL (Real.sqrt_pos.mpr hi)
  refine ⟨t, ht, htpos, ?_⟩
  filter_upwards [hpos, hbound (δ * L) (mul_pos hδ hL)] with i hi hbi
  have hb := div_le_div_of_nonneg_right hbi hL.le
  have hleft : dist (γ a) (γ (a + t i)) / t i =
      (dist (γ a) (γ (a + L * Real.sqrt (τ i))) / Real.sqrt (τ i)) / L := by
    dsimp only [t]
    ring
  rw [hleft]
  convert hb using 1
  field_simp
end Metric

open MeasureTheory Filter
open scoped Topology
namespace Metric
/-- Selected-step bounds are closed under a convergent family of upper coefficients. -/
theorem hasSelectedStepBound_of_tendsto
    {Z : Type*} [PseudoMetricSpace Z] (γ : ℝ → Z) (a : ℝ)
    {J : Type*} {l : Filter J} [NeBot l] {b : J → ℝ} {B : ℝ}
    (hb : Tendsto b l (nhds B))
    (hsteps : ∀ᶠ j in l, HasSelectedStepBound γ a (b j)) :
    HasSelectedStepBound γ a B := by
  intro δ hδ
  obtain ⟨j, hj, hbj⟩ := (hsteps.and
    (hb.eventually_lt_const (lt_add_of_pos_right B (half_pos hδ)))).exists
  obtain ⟨t, ht, hpos, hbound⟩ := hj (δ / 2) (half_pos hδ)
  refine ⟨t, ht, hpos, ?_⟩
  filter_upwards [hbound] with i hi
  linarith
end Metric
