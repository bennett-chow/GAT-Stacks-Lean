/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted lifting of the common regular labels.
-/
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Hausdorff

/-! # Lifting the regular labels through singleton fibers

For a closed set in the compact source, the inverse image under the lift
equals the inverse image of its closed image under the given labels.
Only the fibers above these labels have to be singletons.
-/

open Set

namespace MMPCheck.Projective

/-- Lift the labels continuously through a compact source into an embedded
regular locus. The lift is dense whenever the inverse image of the given
labels is dense in that locus. -/
theorem proper_section {X N G V : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace N] [T2Space N] [TopologicalSpace G] [TopologicalSpace V]
    (r : X → N) (b : G → N) (lab : V → X) (hr : Continuous r)
    (hsur : Function.Surjective r) (hb : Continuous b) (hl : Topology.IsEmbedding lab)
    (hu : ∀ z x y, r x = b z → r y = b z → x = y)
    (hv : ∀ z x, r x = b z → x ∈ range lab) :
    ∃ i : G → V, Continuous i ∧ (∀ z, r (lab (i z)) = b z) ∧
      (Dense ((r ∘ lab) ⁻¹' range b) → DenseRange i) := by
  have hex : ∀ z, ∃ v, r (lab v) = b z := by
    intro z
    obtain ⟨x, hx⟩ := hsur (b z)
    obtain ⟨v, hv'⟩ := hv z x hx
    exact ⟨v, (congrArg r hv').trans hx⟩
  obtain ⟨i, hi⟩ := Classical.axiomOfChoice hex
  refine ⟨i, ?_, hi, ?_⟩
  · rw [hl.continuous_iff, continuous_iff_isClosed]
    intro C hC
    have he : (lab ∘ i) ⁻¹' C = b ⁻¹' (r '' C) := by
      apply Set.ext
      intro z
      constructor
      · exact fun hz => ⟨lab (i z), hz, hi z⟩
      rintro ⟨x, hx, h⟩
      change lab (i z) ∈ C
      rwa [hu z _ _ (hi z) h]
    rw [he]
    exact (hC.isCompact.image hr).isClosed.preimage hb
  intro hd
  refine Dense.mono ?_ hd
  rintro v ⟨z, hz⟩
  exact ⟨z, hl.injective (hu z _ _ (hi z) hz.symm)⟩

end MMPCheck.Projective
