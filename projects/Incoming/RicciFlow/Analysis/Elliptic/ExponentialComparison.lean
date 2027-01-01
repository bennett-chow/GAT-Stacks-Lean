/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.MeasureTheory.Measure.LocalMass
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Comparison for a strictly increasing exponential source

The input v and candidate u play different roles. At a point where u
increases and v decreases, the source increases strictly. The reference
measure must see every nonempty open set to conclude pointwise order.
-/

open Set Filter
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- The right side of the implicit equation in real Ricci time.
The old potential is v and the proposed new potential is u. -/
noncomputable def exponentialStep (μ : Measure X) (h : ℝ) (v u : X → ℝ) : Measure X :=
  μ.withDensity fun x => ENNReal.ofReal (Real.exp ((u x - v x) / (2 * h)))

namespace IsLocalFixedMass

variable [TopologicalSpace X] [OpensMeasurableSpace X]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {μ : Measure X} [μ.IsOpenPosMeasure]
  {u v : X → ℝ}

/-- Density comparison on just the strict crossing set suffices.
Only the lower bound on the first measure needs a measurable density. -/
theorem le_of_density (hm : IsLocalFixedMass P m) (hu : u ∈ P) (hv : v ∈ P)
    {f g : X → ℝ≥0∞} (hf : Measurable f)
    (sub : μ.withDensity f ≤ m u) (sup : m v ≤ μ.withDensity g)
    (strict : ∀ᵐ x ∂μ, v x < u x → g x < f x) : u ≤ v := by
  intro x
  by_contra! hx
  let A := {y | v y < u y}
  have ho : IsOpen A := isOpen_lt (hm.continuous v hv) (hm.continuous u hu)
  have ha := ho.measurableSet
  have hpos : μ A ≠ 0 := (ho.measure_pos μ ⟨x, hx⟩).ne'
  have hle : (μ.withDensity f) A ≤ (μ.withDensity g) A :=
    (sub A).trans ((hm.measure_lt_le hu hv).trans (sup A))
  have fin : (μ.withDensity f) A ≠ ⊤ :=
    ne_top_of_le_ne_top (hm.finite u hu) ((sub A).trans (measure_mono (subset_univ A)))
  rw [withDensity_apply _ ha] at fin
  rw [withDensity_apply _ ha, withDensity_apply _ ha] at hle
  have ge : ∀ᵐ y ∂μ.restrict A, g y < f y := (ae_restrict_iff' ha).mpr strict
  have gt := lintegral_strict_mono (μ := μ.restrict A) (by simp [hpos])
    hf.aemeasurable (ne_top_of_le_ne_top fin (lintegral_mono_ae (ae_le_of_ae_lt ge))) ge
  exact gt.not_ge hle

/-- Ordered old data give ordered sub- and supersolutions, including
at points of reference measure zero. -/
theorem le_of_exponential (hm : IsLocalFixedMass P m) (hu : u ∈ P) (hv : v ∈ P)
    {h : ℝ} (hh : 0 < h) {a b : X → ℝ} (ha : Measurable a) (hab : a ≤ᵐ[μ] b)
    (sub : exponentialStep μ h a u ≤ m u) (sup : m v ≤ exponentialStep μ h b v) :
    u ≤ v := by
  apply hm.le_of_density hu hv _ sub sup
  · filter_upwards [hab] with x hx
    intro hxu
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
      (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) (by positivity)))
  · exact (Real.continuous_exp.measurable.comp
      (((hm.continuous u hu).measurable.sub ha).div_const (2 * h))).ennreal_ofReal

end IsLocalFixedMass

end MeasureTheory
