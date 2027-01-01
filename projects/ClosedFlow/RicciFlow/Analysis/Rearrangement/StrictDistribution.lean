/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Support

/-! # The actual strict-superlevel distribution, retaining its jumps -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace RicciFlow.Analysis.Rearrangement

/-- For a finite measure, strict-superlevel volume is right-continuous even
when level sets have positive measure. No atom-free hypothesis is used. -/
theorem continuousWithinAt_real_superlevel_of_finite
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {u : X → ℝ} (hu : Measurable u) (s : ℝ) :
    ContinuousWithinAt (fun t => μ.real {x | t < u x}) (Ici s) s := by
  have he (t : ℝ) : (∫ r in Ioi t, (1 : ℝ) ∂μ.map u) = μ.real {x | t < u x} := by
    rw [setIntegral_const]
    simp only [smul_eq_mul, mul_one, measureReal_def, Measure.map_apply hu measurableSet_Ioi]
    rfl
  simpa only [he] using
    (integrable_const (1 : ℝ) (μ := μ.map u)).integrableOn.continuousWithinAt_Ici_primitive_Ioi

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]

omit [BorelSpace X] [T2Space X] in
/-- Nonnegative strict-superlevel sets of a compactly supported function have
finite actual measure; no ambient finite-volume assumption is needed. -/
theorem measure_superlevel_lt_top {u : X → ℝ} (hc : HasCompactSupport u)
    {s : ℝ} (hs : 0 ≤ s) : μ {x | s < u x} < ⊤ := by
  apply (measure_mono (show {x | s < u x} ⊆ tsupport u from ?_)).trans_lt hc.measure_lt_top
  intro x hx
  apply subset_tsupport u
  change u x ≠ 0
  intro hz
  change s < u x at hx
  rw [hz] at hx
  exact (not_lt_of_ge hs) hx

omit [BorelSpace X] [T2Space X] in
/-- Real-valued strict-superlevel volume is antitone on the nonnegative
half-line, where compact support makes all measures finite. -/
theorem antitoneOn_real_superlevel {u : X → ℝ} (hc : HasCompactSupport u) :
    AntitoneOn (fun s => μ.real {x | s < u x}) (Ici 0) := by
  intro a ha b _ hab
  exact measureReal_mono (fun _ hx => hab.trans_lt hx)
    (measure_superlevel_lt_top μ hc ha).ne

omit [T2Space X] in
/-- Compact support gives right continuity of the actual positive-value
distribution, without asserting absolute continuity or absence of plateaux. -/
theorem continuousWithinAt_real_superlevel {u : X → ℝ} (hu : Continuous u)
    (hc : HasCompactSupport u) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousWithinAt (fun t => μ.real {x | t < u x}) (Ici s) s := by
  let ν := μ.restrict (tsupport u)
  let : IsFiniteMeasure ν := ⟨by
    simpa only [ν, Measure.restrict_apply_univ] using hc.measure_lt_top⟩
  have he (t : ℝ) (ht : 0 ≤ t) : ν.real {x | t < u x} = μ.real {x | t < u x} := by
    have hsub : {x | t < u x} ⊆ tsupport u := by
      intro x hx
      apply subset_tsupport u
      change u x ≠ 0
      intro hz
      change t < u x at hx
      rw [hz] at hx
      exact (not_lt_of_ge ht) hx
    dsimp only [ν]
    rw [measureReal_def, measureReal_def,
      Measure.restrict_apply (isOpen_lt continuous_const hu).measurableSet,
      inter_eq_left.mpr hsub]
  exact (continuousWithinAt_real_superlevel_of_finite ν hu.measurable s).congr_of_mem
    (fun t ht => (he t (hs.trans ht)).symm) (mem_Ici.mpr le_rfl)

omit [BorelSpace X] [T2Space X] in
/-- A nonempty strict superlevel of a continuous compactly supported function
has positive real volume whenever the measure is positive on nonempty open sets. -/
theorem real_superlevel_pos [μ.IsOpenPosMeasure] {u : X → ℝ} (hu : Continuous u)
    (hc : HasCompactSupport u) {s : ℝ} (hs : 0 ≤ s) (hne : ∃ x, s < u x) :
    0 < μ.real {x | s < u x} := by
  exact ENNReal.toReal_pos
    ((isOpen_lt continuous_const hu).measure_ne_zero μ hne)
    (measure_superlevel_lt_top μ hc hs).ne

end RicciFlow.Analysis.Rearrangement
