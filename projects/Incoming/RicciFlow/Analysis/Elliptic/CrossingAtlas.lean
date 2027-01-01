/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CrossingEnvelope
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # A common integrable bound from a finite system of charts

We work with any countable sequence of regularization parameters.
Taking a pointwise supremum on the base avoids any choice of chart
at a point in an overlap. We check boundedness before using that
supremum as an upper bound.
-/

open Filter

namespace MeasureTheory

variable {X Z κ ι : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [Fintype κ] [Fintype ι] {μ : Measure X} {ν : Measure Z}

/-- Domination by a finite sum of pushforwards suffices. Repeated
charts are allowed, so bounded chart Jacobians can be absorbed in
the multiplicities. -/
theorem domination_of_charts {φ : κ → Z → X} (mφ : ∀ k, Measurable (φ k))
    (cover : μ ≤ ∑ k, ν.map (φ k)) {F : ℕ → X → ℝ}
    (mF : ∀ j, Measurable (F j))
    (bound : ∀ k, ∃ g : Z → ℝ, Integrable g ν ∧
      ∀ᵐ z ∂ν, ∀ j, |F j (φ k z)| ≤ g z) :
    ∃ G : X → ℝ, Integrable G μ ∧ ∀ j, ∀ᵐ x ∂μ, |F j x| ≤ G x := by
  let G := fun x => ⨆ j, |F j x|
  have mg : Measurable G := Measurable.iSup fun j => (continuous_abs.measurable.comp (mF j))
  have localBound (k) : ∀ᵐ z ∂ν, ∀ j, |F j (φ k z)| ≤ G (φ k z) := by
    obtain ⟨g, _, hg⟩ := bound k
    filter_upwards [hg] with z hz
    intro j
    exact le_ciSup (f := fun i => |F i (φ k z)|)
      ⟨g z, Set.forall_mem_range.mpr hz⟩ j
  refine ⟨G, ?_, ?_⟩
  · apply Integrable.mono_measure _ cover
    refine integrable_finsetSum_measure.mpr fun k _ => ?_
    rw [integrable_map_measure mg.aestronglyMeasurable (mφ k).aemeasurable]
    obtain ⟨g, ig, hg⟩ := bound k
    refine ig.mono' (mg.comp (mφ k)).aestronglyMeasurable ?_
    filter_upwards [hg, localBound k] with z hz h
    have pos : 0 ≤ G (φ k z) := (abs_nonneg _).trans (h 0)
    rw [Function.comp_apply, Real.norm_of_nonneg pos]
    exact ciSup_le hz
  · intro j
    apply Eventually.filter_mono (ae_mono cover)
    refine ae_finsetSum_measure_iff.mpr fun k _ => ?_
    refine (ae_map_iff (μ := ν) (p := fun x => |F j x| ≤ G x) (mφ k).aemeasurable
      (measurableSet_le (continuous_abs.measurable.comp (mF j)) mg)).mpr ?_
    exact (localBound k).mono fun _ h => h j

/-- The local comparisons can have different constants, affine
coordinates, units and discrepancies. The exponent and majorant both
work for the whole sequence. -/
theorem normal_crossing_domination
    {φ : κ → (ι → ℂ) → X} (mφ : ∀ k, Measurable (φ k))
    (cover : μ ≤ ∑ k, (polydiskArea ι).map (φ k))
    {f : ℕ → X → ℝ} (mf : ∀ j, Measurable (f j))
    {m M a : κ → ι → ℝ} {A : κ → ℝ}
    (hm : ∀ k i, 0 < m k i) (ha : ∀ k i, -1 < a k i) (hA : ∀ k, 0 ≤ A k)
    (charts : ∀ k, ∀ᵐ z ∂polydiskArea ι, ∀ j, ∃ s : ι → ℝ,
      (∀ i, m k i * ‖z i‖ ^ 2 ≤ s i ∧ s i ≤ M k i) ∧
      0 ≤ f j (φ k z) ∧ f j (φ k z) ≤ A k * ∏ i, (s i) ^ a k i) :
    ∃ p : ℝ, 1 < p ∧ ∃ G : X → ℝ, Integrable G μ ∧
      ∀ j, ∀ᵐ x ∂μ, |f j x ^ p| ≤ G x := by
  obtain ⟨p, hp, pow⟩ := exists_discrepancy_power
    (a := fun q : κ × ι => a q.1 q.2) (fun q => ha q.1 q.2)
  refine ⟨p, hp, domination_of_charts mφ cover
    (F := fun j x => f j x ^ p) (fun j => (mf j).pow_const p) ?_⟩
  intro k
  obtain ⟨g, ig, hg⟩ := exists_crossing_envelope (a := a k) (M := M k)
    (hm k) (hA k) (zero_lt_one.trans hp) (fun i => pow (k, i))
  refine ⟨g, ig, ?_⟩
  filter_upwards [hg, charts k] with z hz h
  intro j
  obtain ⟨s, hs, pos, le⟩ := h j
  rw [abs_of_nonneg (Real.rpow_nonneg pos p)]
  exact hz s _ hs pos le

end MeasureTheory
