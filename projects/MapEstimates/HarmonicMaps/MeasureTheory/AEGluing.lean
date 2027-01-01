/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Gluing almost-everywhere compatible representatives

A countable measurable cover allows local functions that agree a.e. on overlaps
to be represented by one global function. The values on the exceptional null
sets are immaterial; no unjustified pointwise overlap agreement is assumed.
-/
open MeasureTheory Filter Set
noncomputable section
namespace MeasureTheory
variable {X F ι : Type*} [MeasurableSpace X] [Countable ι] {μ : Measure X}

/-- Glue local representatives that agree a.e. on the overlaps of a countable cover. -/
theorem exists_ae_eq_restrict_of_countable_cover
    (U : ι → Set X) (hU : ∀ j, MeasurableSet (U j))
    (hcover : ∀ x, ∃ j, x ∈ U j) (f : ι → X → F)
    (hcompat : ∀ i j, f i =ᵐ[μ.restrict (U i ∩ U j)] f j) :
    ∃ g : X → F, ∀ j, g =ᵐ[μ.restrict (U j)] f j := by
  let g : X → F := fun x => f (hcover x).choose x
  refine ⟨g, ?_⟩
  intro j
  have ha : ∀ᵐ x ∂μ, ∀ i, x ∈ U i ∩ U j → f i x = f j x :=
    ae_all_iff.mpr fun i => ae_imp_of_ae_restrict (hcompat i j)
  filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem (hU j)] with x hx hxU
  exact hx (hcover x).choose ⟨(hcover x).choose_spec, hxU⟩
end MeasureTheory
