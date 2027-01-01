import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Sets.Opens

/-! Nested real-parameter cutoffs leaving an open gluing buffer around the core update. -/
noncomputable section
open Set Topology TopologicalSpace
open scoped unitInterval
namespace Smoothability

/-- A base cutoff is one near the given compact core and already zero off a closed subset
contained in the requested patch. -/
theorem exists_buffered_patch_time {P : Type*} [TopologicalSpace P] [RegularSpace P]
    [LocallyCompactSpace P] (U : Opens P) (K : Set P) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V : Opens P, K ⊆ V ∧ ∃ D : Set P, IsClosed D ∧ (V : Set P) ⊆ D ∧ D ⊆ U ∧
      ∃ τ : C(P, I), (∀ p ∈ V, τ p = 1) ∧ ∀ p ∉ D, τ p = 0 := by
  obtain ⟨D, _, hDc, hKint, hDU⟩ := exists_compact_closed_between hK U.isOpen hKU
  obtain ⟨L, hLc, _, hKL, hLD⟩ := exists_compact_closed_between hK isOpen_interior hKint
  have hd : Disjoint L (interior D)ᶜ := Set.disjoint_left.mpr (fun _ hp hq => hq (hLD hp))
  obtain ⟨f, hzero, hone, hr⟩ :=
    exists_continuous_zero_one_of_isCompact hLc isOpen_interior.isClosed_compl hd
  let v : C(P, I) := ⟨fun p => ⟨f p, hr p⟩, f.continuous.subtype_mk _⟩
  let τ : C(P, I) := ⟨fun p => unitInterval.symm (v p),
    unitInterval.continuous_symm.comp v.continuous⟩
  refine ⟨⟨interior L, isOpen_interior⟩, hKL, D, hDc,
    (interior_subset.trans hLD).trans interior_subset, hDU, τ, ?_, ?_⟩
  · intro p hp
    have hv : v p = 0 := Subtype.ext (hzero (interior_subset hp))
    exact (congrArg unitInterval.symm hv).trans unitInterval.symm_zero
  · intro p hp
    have hv : v p = 1 := Subtype.ext (hone (fun h => hp (interior_subset h)))
    exact (congrArg unitInterval.symm hv).trans unitInterval.symm_one

end Smoothability
