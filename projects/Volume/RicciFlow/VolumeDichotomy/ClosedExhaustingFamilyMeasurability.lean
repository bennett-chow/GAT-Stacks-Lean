/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCompactPotentialLimitMean

/-! # Global measurability of the physical potential from compact tests -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- A function measurable on finite chart families capturing arbitrarily close
to full probability is measurable almost everywhere for the original measure.
Neither the families nor their unions need be nested. -/
theorem closedKernel_aestronglyMeasurable_of_compact_families
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (F : X → ℝ)
    (n : ℕ → ℕ) (C : ∀ k, Fin (n k) → Set X) (hc : ∀ k j, MeasurableSet (C k j))
    (dis : ∀ k, Pairwise fun i j => Disjoint (C k i) (C k j))
    (mass : Tendsto (fun k => ∑ j, μ.real (C k j)) atTop (𝓝 1))
    (meas : ∀ k j, AEStronglyMeasurable F (μ.restrict (C k j))) : AEStronglyMeasurable F μ := by
  let U k := ⋃ j, C k j
  have mU k : MeasurableSet (U k) := MeasurableSet.iUnion (hc k)
  have cover := MeasurableSet.iUnion mU
  have one : μ.real (⋃ k, U k) = 1 := by
    apply le_antisymm ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
    apply le_of_tendsto mass
    exact .of_forall fun k => (measureReal_iUnion_fintype (dis k) (hc k)).ge.trans
      (measureReal_mono (subset_iUnion U k))
  have zero : μ (⋃ k, U k)ᶜ = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    rw [probReal_compl_eq_one_sub cover, one, sub_self]
  have ae : ∀ᵐ x ∂μ, x ∈ ⋃ k, U k := (measure_eq_zero_iff_ae_notMem.mp zero).mono
    fun _ h => not_not.mp h
  have hloc : AEStronglyMeasurable F (μ.restrict (⋃ k, U k)) :=
    aestronglyMeasurable_iUnion_iff.mpr fun k => aestronglyMeasurable_iUnion_iff.mpr (meas k)
  rwa [Measure.restrict_eq_self_of_ae_mem ae] at hloc

end RicciFlow.VolumeDichotomy
