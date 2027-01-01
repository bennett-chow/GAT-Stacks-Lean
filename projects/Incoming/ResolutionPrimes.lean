/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the exceptional primes on the given resolution.
-/
import CrossingResolution
import FieldComparison

/-! # The pullback field and exceptional primes of the resolution

A single nonempty isomorphism open determines the function field map.
At codimension one the complement of the isomorphism locus consists
precisely of the generic points of the listed exceptional divisors.
-/

open CategoryTheory AlgebraicGeometry
open private canonical_pullback from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield

namespace MMPCheck.Projective

variable {M X : Scheme.{0}} {δ : Type*} {z : δ → M} {n : ℕ} {p : M ⟶ X}

/-- The field map induced by the resolution is characterized by its action
on the elements of the stalks, including those over the exceptional set. -/
theorem resolution_field [IsIntegral M] [IsIntegral X] (h : ResolutionCoordinates p z n) :
    ∃! e : X.functionField ≃+* M.functionField, respects_stalks p e := by
  obtain ⟨x, U, hx, hi⟩ := h.nonempty
  obtain ⟨e, he⟩ := canonical_pullback p U ⟨⟨p x, hx⟩⟩ hi
  exact ⟨e, he, fun f hf => field_pullback_unique p f e hf he⟩

/-- A codimension-one point outside the list of exceptional generic points
has an isomorphism neighborhood downstairs. -/
theorem off_exceptional_prime (h : ResolutionCoordinates p z n)
    (hz : ∀ i, Order.coheight (z i) = 1) (y : M) (hy : Order.coheight y = 1)
    (hn : y ∉ Set.range z) : ∃ U : X.Opens, p y ∈ U ∧ IsIso (p ∣_ U) := by
  apply (h.support y).mp
  intro i hi
  have hlt : y < z i := lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hi, fun hle =>
    hn ⟨i, (hi.antisymm (Scheme.le_iff_specializes.mp hle)).eq⟩⟩
  have hle := Order.coheight_add_one_le hlt
  rw [hz, hy] at hle
  norm_num at hle

/-- A coefficient function supported on the exceptional primes is the
sum of its values at their distinct generic points. -/
theorem discrepancy_sum [Fintype δ] (z : δ → M) (hz : Function.Injective z)
    (v : M → ℝ) (y : M) (h : y ∉ Set.range z → v y = 0) :
    ∑ i, Set.indicator {z i} (fun _ => v (z i)) y = v y := by
  classical
  by_cases hy : y ∈ Set.range z
  · obtain ⟨j, rfl⟩ := hy
    rw [Finset.sum_eq_single j]
    · exact Set.indicator_of_mem (Set.mem_singleton _) _
    · intro i _ hi
      exact Set.indicator_of_notMem (fun hji => hi (hz (Set.mem_singleton_iff.mp hji).symm)) _
    · exact fun hj => (hj (Finset.mem_univ _)).elim
  rw [h hy]
  exact Finset.sum_eq_zero fun i _ =>
    Set.indicator_of_notMem (fun hi => hy ⟨i, (Set.mem_singleton_iff.mp hi).symm⟩) _

end MMPCheck.Projective
