import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linter

/-! Exact ambient representatives of neighborhoods open in a relatively
open part of a solution set. No compactness or separation assumption is
needed for this conversion. -/

namespace IndexTheory.FredholmOrientation.AmbientNeighborhood

open Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- Restrict a compact set to an actual containing subtype, retaining all points. -/
theorem compact_preimage {K B : Set X} (hK : IsCompact K) (hKB : K ⊆ B) :
    IsCompact ((Subtype.val : B → X) ⁻¹' K) := by
  apply Topology.IsInducing.subtypeVal.isCompact_preimage' hK
  simpa only [Subtype.range_coe] using hKB

/-- If B = U ∩ S with U ambient open, every open N in B has an ambient
open representative whose intersection with S is literally the image of N. -/
theorem exists_open_trace (S U : Set X) (hU : IsOpen U)
    (N : Set ↥(U ∩ S)) (hN : IsOpen N) :
    ∃ O : Set X, IsOpen O ∧ O ⊆ U ∧ O ∩ S = Subtype.val '' N := by
  obtain ⟨V, hV, hVN⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hN
  refine ⟨V ∩ U, hV.inter hU, inter_subset_right, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨hxV, hxU⟩, hxS⟩
    refine ⟨⟨x, hxU, hxS⟩, ?_, rfl⟩
    rw [← hVN]
    exact hxV
  · rintro ⟨y, hy, rfl⟩
    have hyV : y.val ∈ V := by
      change y ∈ (Subtype.val : ↥(U ∩ S) → X) ⁻¹' V
      rw [hVN]
      exact hy
    exact ⟨⟨hyV, y.property.1⟩, y.property.2⟩

end IndexTheory.FredholmOrientation.AmbientNeighborhood

#lint- only unusedArguments simpNF checkType synTaut
