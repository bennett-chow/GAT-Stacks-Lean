/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Local comparison of actual measures -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace RicciFlow.Analysis.Integration.Measure

/-- Measure order can be checked on a countable measurable cover. No local or
global finiteness is needed; disjointification avoids counting overlaps twice. -/
theorem le_of_restrict_le_cover {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {U : ℕ → Set X} (hU : ∀ i, MeasurableSet (U i))
    (hcover : ⋃ i, U i = univ) (hle : ∀ i, μ.restrict (U i) ≤ ν.restrict (U i)) : μ ≤ ν := by
  have hdisj := disjoint_disjointed U
  have hmeas (i : ℕ) : MeasurableSet (disjointed U i) := MeasurableSet.disjointed hU i
  have hcov : ⋃ i, disjointed U i = univ := by rw [iUnion_disjointed, hcover]
  have hlocal (i : ℕ) : μ.restrict (disjointed U i) ≤ ν.restrict (disjointed U i) := by
    have h := Measure.restrict_mono (Subset.refl (disjointed U i)) (hle i)
    simpa only [Measure.restrict_restrict (hmeas i),
      inter_eq_left.mpr (disjointed_subset U i)] using h
  rw [← Measure.restrict_univ (μ := μ), ← Measure.restrict_univ (μ := ν), ← hcov,
    Measure.restrict_iUnion hdisj hmeas, Measure.restrict_iUnion hdisj hmeas]
  apply Measure.le_iff.mpr
  intro s hs
  simp only [Measure.sum_apply _ hs]
  exact ENNReal.tsum_le_tsum (fun i => Measure.le_iff.mp (hlocal i) s hs)

/-- A pointwise open-neighborhood comparison determines the global measure
order in a Lindelof space, even when the measures are infinite. -/
theorem le_of_locally_restrict_le {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [LindelofSpace X]
    {μ ν : Measure X}
    (hlocal : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ μ.restrict U ≤ ν.restrict U) :
    μ ≤ ν := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h =>
      let := h
      exact le_of_eq (Subsingleton.elim _ _)
  | inr h =>
      let := h
      choose U hU hxU hle using hlocal
      obtain ⟨c, hc⟩ := isLindelof_univ.indexed_countable_subcover U hU
        (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
      apply le_of_restrict_le_cover (fun i => (hU (c i)).measurableSet)
        (univ_subset_iff.mp hc) (fun i => hle (c i))

/-- Equality follows from local equality on neighborhoods; no sigma-finiteness
or finite total mass is added to this local-to-global step. -/
theorem eq_of_locally_restrict_eq {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [LindelofSpace X]
    {μ ν : Measure X}
    (hlocal : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ μ.restrict U = ν.restrict U) :
    μ = ν := by
  apply le_antisymm
  · apply le_of_locally_restrict_le
    intro x
    obtain ⟨U, hU, hx, he⟩ := hlocal x
    exact ⟨U, hU, hx, he.le⟩
  · apply le_of_locally_restrict_le
    intro x
    obtain ⟨U, hU, hx, he⟩ := hlocal x
    exact ⟨U, hU, hx, he.ge⟩

/-- Uniform multiplicative bounds tending to one imply exact measure order,
including infinite values. -/
theorem le_of_le_smul_pow {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (d : ℕ)
    (hbound : ∀ K : ℝ≥0, 1 < K → μ ≤ (K : ℝ≥0∞) ^ d • ν) : μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro s hs
  have hlim : Tendsto (fun K : ℝ≥0 => (K : ℝ≥0∞) ^ d * ν s)
      (𝓝[>] 1) (𝓝 (ν s)) := by
    have hcoe : Tendsto (fun K : ℝ≥0 => (K : ℝ≥0∞)) (𝓝[>] 1) (𝓝 1) :=
      ENNReal.continuous_coe.continuousAt.tendsto.mono_left inf_le_left
    simpa only [one_pow, one_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.Tendsto.pow (n := d) hcoe) (Or.inl (by simp))
  apply ge_of_tendsto hlim
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [] with K hK1
  simpa only [Measure.smul_apply, smul_eq_mul] using Measure.le_iff.mp (hbound K hK1) s hs

/-- Local multiplicative measure comparisons with distortion arbitrarily close
to one imply exact global order. The exponent may be zero and either measure
may take the value infinity. -/
theorem le_of_locally_restrict_le_smul_pow {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [LindelofSpace X]
    {μ ν : Measure X} (d : ℕ)
    (hlocal : ∀ K : ℝ≥0, 1 < K → ∀ x : X, ∃ U : Set X,
      IsOpen U ∧ x ∈ U ∧ μ.restrict U ≤ (K : ℝ≥0∞) ^ d • ν.restrict U) :
    μ ≤ ν := by
  have hK (K : ℝ≥0) (hK : 1 < K) : μ ≤ (K : ℝ≥0∞) ^ d • ν := by
    apply le_of_locally_restrict_le
    intro x
    obtain ⟨U, hU, hx, hle⟩ := hlocal K hK x
    exact ⟨U, hU, hx, by simpa only [Measure.restrict_smul] using hle⟩
  exact le_of_le_smul_pow d hK

end RicciFlow.Analysis.Integration.Measure
