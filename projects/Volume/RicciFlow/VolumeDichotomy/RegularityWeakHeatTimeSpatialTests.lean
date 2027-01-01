/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatTimeFamilyLocalization

/-! # The simultaneous continuation for all compact spatial tests in one chart

Use `Ω = interior C` for the fixed compact chart ball whose closure lies inside
the ambient chart. Bounds for the raw coordinate on all of `C` produce the
single Baire patch before any spatial test is selected. Constants in that
producer may depend on the individual test; the time patch itself is common.
-/
noncomputable section
open Set MeasureTheory TopologicalSpace
open scoped Distributions
namespace RicciFlow.VolumeDichotomy

/-- On each common good slab, every actual smooth compact spatial test in
`Ω` satisfies its weak time equation. This supplies all spatial tests required
by an interior regularity argument on `Ω`. -/
theorem weakHeatTime_all_spatial_tests_on_common_gap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Opens E)
    {U q : 𝓓(Ω, ℝ) → ℝ → ℝ} {A B l r : ℝ} (hAB : A < B)
    (hU : ∀ ψ, ContinuousOn (U ψ) (Ioo A B))
    (hq : ∀ ψ, IntervalIntegrable (q ψ) volume A B)
    (hl : l ∈ Ioo A B) (hr : r ∈ Ioo A B) (hlr : l < r)
    (hgap : Disjoint (Subtype.val '' weakHeatTimeFamilySupport
      (fun (ψ : 𝓓(Ω, ℝ)) (t : Ioo A B) =>
        weakHeatTimePrimitive (U ψ) (q ψ) A t.val)) (Ioo l r)) :
    ∀ ψ : 𝓓(Ω, ℝ), WeakHeatTimeEquationOn (U ψ) (q ψ) ⟨Ioo l r, isOpen_Ioo⟩ :=
  weakHeatTime_family_equationOn_common_gap hAB hU hq hl hr hlr hgap

/-- Simultaneous Baire continuation indexed by the entire space of compact
smooth spatial tests. The same closed bad-time set and the same patch are
used for all tests; no separate scalar support is used to obtain a good slab. -/
theorem weakHeatTime_all_spatial_tests_of_retained_patches
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Opens E)
    {U q : 𝓓(Ω, ℝ) → ℝ → ℝ} {A B : ℝ} (hAB : A < B)
    (hU : ∀ ψ, ContinuousOn (U ψ) (Ioo A B))
    (hq : ∀ ψ, IntervalIntegrable (q ψ) volume A B)
    (hpatch : ∀ S : Set (Ioo A B), IsClosed S → S.Nonempty →
      (∀ ψ : 𝓓(Ω, ℝ), WeakHeatTimeGapFTCOff (U ψ) (q ψ) S) →
      ∃ V : Set (Ioo A B), IsOpen V ∧ (S ∩ V).Nonempty ∧
        ∀ ψ : 𝓓(Ω, ℝ), WeakHeatTimeRetainedIdentityPatch (U ψ) (q ψ) S V) :
    weakHeatTimeFamilySupport
        (fun (ψ : 𝓓(Ω, ℝ)) (t : Ioo A B) =>
          weakHeatTimePrimitive (U ψ) (q ψ) A t.val) = ∅ ∧
      ∀ ψ : 𝓓(Ω, ℝ), WeakHeatTimeEquationOn (U ψ) (q ψ) ⟨Ioo A B, isOpen_Ioo⟩ :=
  weakHeatTime_family_equations_of_retained_patches hAB hU hq hpatch

end RicciFlow.VolumeDichotomy
