/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Topology.Algebra.Support
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

/-!
# Closed support of a finite sum

The closed support inclusion is shared by Euclidean and intrinsic nested
cutoff constructions. It needs no topology on the target or continuity of
the functions, and permits cancellation.
-/

open Set
open scoped BigOperators

/-- The closed support of a finite sum is contained in the finite union of
the closed supports of its summands. Cancellation is permitted. -/
theorem Finset.tsupport_sum_subset {ι X F : Type*} [TopologicalSpace X] [AddCommMonoid F]
    (s : Finset ι) (f : ι → X → F) :
    tsupport (fun x => ∑ i ∈ s, f i x) ⊆ ⋃ i ∈ s, tsupport (f i) := by
  apply closure_minimal _ (isClosed_biUnion_finset fun _ _ => isClosed_tsupport _)
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (Finset.support_sum s f hx)
  obtain ⟨hi, hxi⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, subset_tsupport _ hxi⟩⟩

