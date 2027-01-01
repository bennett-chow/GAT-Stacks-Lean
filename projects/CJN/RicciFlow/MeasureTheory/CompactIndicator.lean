/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space

/-! Finite-energy restrictions of continuous data to relatively compact domains. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace MeasureTheory

/-- A continuous function restricted by an indicator inside a compact set
belongs to every Lp, with no regularity assumption on the set boundary. -/
theorem _root_.Continuous.memLp_indicator_of_subset_compact
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {f : X → ℝ} (hf : Continuous f) {A K : Set X} (hA : MeasurableSet A)
    (hK : IsCompact K) (hAK : A ⊆ K) (p : ℝ≥0∞) : MemLp (A.indicator f) p μ := by
  have hc : HasCompactSupport (A.indicator f) :=
    hK.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (Set.support_indicator_subset.trans hAK) hK.isClosed)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  apply hc.memLp_of_bound (hf.aestronglyMeasurable.indicator hA) (max B 0)
  filter_upwards [] with x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    exact (hB x (hAK hx)).trans (le_max_left _ _)
  · rw [indicator_of_notMem hx, norm_zero]
    exact le_max_right _ _

/-- The L2 norm of the actual indicator forcing is its domain square integral. -/
theorem norm_toLp_indicator_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {A : Set X} (hA : MeasurableSet A) (hF : MemLp (A.indicator f) 2 μ) :
    ‖hF.toLp (A.indicator f)‖ ^ 2 = ∫ x in A, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  calc
    _ = ∫ x, A.indicator (fun y => f y ^ 2) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      by_cases hxA : x ∈ A
      · rw [indicator_of_mem hxA, indicator_of_mem hxA]
      · rw [indicator_of_notMem hxA, indicator_of_notMem hxA]
        norm_num
    _ = _ := integral_indicator hA

end MeasureTheory
