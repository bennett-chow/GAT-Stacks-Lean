/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/

import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Geometry.Manifold.ChartedSpace

/-! Countable topology of a bundle from its base and fiber. -/
open Set Bundle

namespace FiberBundle

/-- A bundle over a second-countable base with second-countable model fiber
has a second-countable total space. -/
theorem secondCountableTopology_totalSpace {B F : Type*} {V : B → Type*}
    [TopologicalSpace B] [TopologicalSpace F] [∀ b, TopologicalSpace (V b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
    [SecondCountableTopology B] [SecondCountableTopology F] :
    SecondCountableTopology (TotalSpace F V) := by
  let e := trivializationAt F V
  obtain ⟨c, hc, hcover⟩ := isLindelof_univ.elim_countable_subcover
    (fun b => (e b).baseSet) (fun b => (e b).open_baseSet)
    (show (univ : Set B) ⊆ ⋃ b, (e b).baseSet from
      fun b _ => mem_iUnion.mpr ⟨b, mem_baseSet_trivializationAt F V b⟩)
  let : Countable c := hc.to_subtype
  let : ∀ b : c, SecondCountableTopology (e b.val).source :=
    fun b => (e b.val).toOpenPartialHomeomorph.secondCountableTopology_source
  apply TopologicalSpace.secondCountableTopology_of_countable_cover
    (fun b : c => (e b.val).open_source)
  apply eq_univ_of_forall
  intro z
  obtain ⟨b, hb⟩ := mem_iUnion.mp (hcover (mem_univ z.proj))
  obtain ⟨hbc, hz⟩ := mem_iUnion.mp hb
  exact mem_iUnion.mpr ⟨⟨b, hbc⟩, (e b).mem_source.mpr hz⟩

end FiberBundle
