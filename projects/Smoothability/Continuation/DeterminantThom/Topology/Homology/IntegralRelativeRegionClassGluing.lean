/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.IntegralRelativeRegionCohomology
import Continuation.DeterminantThom.Topology.Homology.IntegralRelativeClassUniqueness

/-! # IntegralRelativeRegionClassGluing
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralRelativeRegionClassGluing
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set HomologicalComplex
open IntegralRelativeMayerVietoris IntegralRelativeSubsetTransport
open IntegralRelativeRegionCohomology RelativeMayerVietorisOverlapMaps
variable {X : Type} [TopologicalSpace X]

/-- Original overlap restriction commutes with the explicit nested pair
homeomorphisms on the left region. -/
theorem overlap_left_nested (n : ℕ) (S A B : Set X) :
    (nestedPull n S (A ∪ B) (A ∩ B) (fun _ h => Or.inl h.1)).comp
      (restriction n S A (A ∩ B) inter_subset_left) =
    (integralRelativeCohomologyMap n
      (leftMap (onSubspace (A ∪ B) A) (onSubspace (A ∪ B) B))
      (show MapsTo (leftMap (onSubspace (A ∪ B) A) (onSubspace (A ∪ B) B))
        (onSubspace (onSubspace (A ∪ B) A ∩ onSubspace (A ∪ B) B) (onSubspace (A ∪ B) S))
        (onSubspace (onSubspace (A ∪ B) A) (onSubspace (A ∪ B) S)) from fun _ h => h)).comp
      (nestedPull n S (A ∪ B) A subset_union_left) := by
  rw [nestedPull, IntegralRelativeRegionCohomology.restriction, nestedPull, ←
    integralRelativeCohomologyMap_comp,
    ← integralRelativeCohomologyMap_comp]
  rfl

/-- The analogous right-region square is strict on original pullbacks. -/
theorem overlap_right_nested (n : ℕ) (S A B : Set X) :
    (nestedPull n S (A ∪ B) (A ∩ B) (fun _ h => Or.inl h.1)).comp
      (restriction n S B (A ∩ B) inter_subset_right) =
    (integralRelativeCohomologyMap n
      (rightMap (onSubspace (A ∪ B) A) (onSubspace (A ∪ B) B))
      (show MapsTo (rightMap (onSubspace (A ∪ B) A) (onSubspace (A ∪ B) B))
        (onSubspace (onSubspace (A ∪ B) A ∩ onSubspace (A ∪ B) B) (onSubspace (A ∪ B) S))
        (onSubspace (onSubspace (A ∪ B) B) (onSubspace (A ∪ B) S)) from fun _ h => h)).comp
      (nestedPull n S (A ∪ B) B subset_union_right) := by
  rw [nestedPull, IntegralRelativeRegionCohomology.restriction, nestedPull, ←
    integralRelativeCohomologyMap_comp,
    ← integralRelativeCohomologyMap_comp]
  rfl

/-- Compatible classes on two actual open regions glue on their union,
with the result stated using the original region restrictions. -/
theorem glue (S A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (n : ℕ)
    (a : integralRelativeCohomology n (onSubspace A S))
    (b : integralRelativeCohomology n (onSubspace B S))
    (hab : restriction n S A (A ∩ B) inter_subset_left a =
      restriction n S B (A ∩ B) inter_subset_right b) :
    ∃ x : integralRelativeCohomology n (onSubspace (A ∪ B) S),
      restriction n S (A ∪ B) A subset_union_left x = a ∧
        restriction n S (A ∪ B) B subset_union_right x = b := by
  let V := A ∪ B
  let A' := onSubspace V A
  let B' := onSubspace V B
  let S' := onSubspace V S
  have hc : A' ∪ B' = univ := by
    ext p
    exact iff_true_intro p.property
  have hab' : homologyMap (leftRestriction S' A' B') n
        (nestedPull n S V A subset_union_left a) =
      homologyMap (rightRestriction S' A' B') n
        (nestedPull n S V B subset_union_right b) := by
    have h := congrArg (nestedPull n S V (A ∩ B) (fun _ hp => Or.inl hp.1)) hab
    change ((nestedPull n S V (A ∩ B) _).comp
      (restriction n S A (A ∩ B) inter_subset_left)) a =
      ((nestedPull n S V (A ∩ B) _).comp
        (restriction n S B (A ∩ B) inter_subset_right)) b at h
    rw [overlap_left_nested, overlap_right_nested] at h
    exact h
  obtain ⟨x, hxA, hxB⟩ := IntegralRelativeClassGluing.glue S' A' B'
    (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val) hc n
    (nestedPull n S V A subset_union_left a) (nestedPull n S V B subset_union_right b) hab'
  refine ⟨x, ?_, ?_⟩
  · apply (nestedPull_bijective n S V A subset_union_left).injective
    change ((nestedPull n S V A _).comp (restriction n S V A _)) x = _
    rw [restriction_nested]
    exact hxA
  · apply (nestedPull_bijective n S V B subset_union_right).injective
    change ((nestedPull n S V B _).comp (restriction n S V B _)) x = _
    rw [restriction_nested]
    exact hxB

/-- The precise original overlap vanishing gives unique detection on a
union of open regions. Every nested support is an explicit original pair. -/
theorem unique (S A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (n : ℕ)
    (hvan : Subsingleton (integralRelativeCohomology n (onSubspace (A ∩ B) S)))
    (x y : integralRelativeCohomology (n + 1) (onSubspace (A ∪ B) S))
    (hAx : restriction (n + 1) S (A ∪ B) A subset_union_left x =
      restriction (n + 1) S (A ∪ B) A subset_union_left y)
    (hBx : restriction (n + 1) S (A ∪ B) B subset_union_right x =
      restriction (n + 1) S (A ∪ B) B subset_union_right y) : x = y := by
  let V := A ∪ B
  let A' := onSubspace V A
  let B' := onSubspace V B
  let S' := onSubspace V S
  have hc : A' ∪ B' = univ := by
    ext p
    exact iff_true_intro p.property
  let := hvan
  let : Subsingleton (integralRelativeCohomology n (onSubspace (A' ∩ B') S')) :=
    nested S V (A ∩ B) (fun _ hp => Or.inl hp.1) n
  apply IntegralRelativeClassUniqueness.unique S' A' B'
    (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val) hc n
    (ModuleCat.isZero_of_subsingleton _) x y
  · have h := congrArg (nestedPull (n + 1) S V A subset_union_left) hAx
    change ((nestedPull (n + 1) S V A _).comp (restriction (n + 1) S V A _)) x =
      ((nestedPull (n + 1) S V A _).comp (restriction (n + 1) S V A _)) y at h
    rw [restriction_nested] at h
    exact h
  · have h := congrArg (nestedPull (n + 1) S V B subset_union_right) hBx
    change ((nestedPull (n + 1) S V B _).comp (restriction (n + 1) S V B _)) x =
      ((nestedPull (n + 1) S V B _).comp (restriction (n + 1) S V B _)) y at h
    rw [restriction_nested] at h
    exact h

end IndexTheory.Index.IntegralRelativeRegionClassGluing
