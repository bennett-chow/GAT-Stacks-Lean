/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! # Joint compactness from local compact clock tubes

Each fixed-slice compact set may use its own native survival-point map.
There is no global jointly defined transport-map premise.
-/
noncomputable section
open Set
namespace RicciFlow.VolumeDichotomy
variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- Compact tubes over neighborhoods of every time in a compact band give one
joint compact container. The tubes may be constructed independently from the
native fixed-initial-slice clock maps. No continuity of an artificial global
transport map or properness of the ambient space is required. -/
theorem isCompact_closure_of_locally_compact_clock_tubes
    (clock : M → ℝ) (S : Set M) (B : Set ℝ) (compactBand : IsCompact B)
    (times : ∀ z ∈ S, clock z ∈ B)
    (tubes : ∀ t ∈ B, ∃ δ : ℝ, 0 < δ ∧ ∃ C : Set M, IsCompact C ∧
      ∀ z ∈ S, |clock z - t| < δ → z ∈ C) :
    IsCompact (closure S) := by
  classical
  choose δ positive C compactC contained using (fun t : B => tubes t.val t.2)
  let U (t : B) := Ioo ((t : ℝ) - δ t) ((t : ℝ) + δ t)
  have cover : B ⊆ ⋃ t : B, U t := by
    intro t ht
    refine mem_iUnion.mpr ⟨⟨t, ht⟩, ?_⟩
    constructor <;> linarith [positive ⟨t, ht⟩]
  obtain ⟨F, finiteCover⟩ := compactBand.elim_finite_subcover U (fun _ => isOpen_Ioo) cover
  have inside : S ⊆ ⋃ t ∈ F, C t := by
    intro z hz
    obtain ⟨t, ht⟩ := mem_iUnion.mp (finiteCover (times z hz))
    obtain ⟨member, window⟩ := mem_iUnion.mp ht
    have close : |clock z - (t : ℝ)| < δ t := abs_lt.mpr
      ⟨by linarith [window.1], by linarith [window.2]⟩
    exact mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨member, contained t z hz close⟩⟩
  have compactContainer : IsCompact (⋃ t ∈ F, C t) :=
    F.isCompact_biUnion (fun t _ => compactC t)
  exact compactContainer.of_isClosed_subset isClosed_closure
    (closure_minimal inside compactContainer.isClosed)

end RicciFlow.VolumeDichotomy
