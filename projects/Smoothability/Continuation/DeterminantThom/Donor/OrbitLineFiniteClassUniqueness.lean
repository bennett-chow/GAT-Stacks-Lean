/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Donor.OrbitLineRegionCohomology

/-! # OrbitLineFiniteClassUniqueness
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineFiniteClassUniqueness
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set Topology Bundle
open OrbitPrincipalFiber OrbitAssociatedLine OrbitLineSmallPair OrbitLineMayerVietoris
open OrbitLineRegionCohomology
variable {X : Type} [MulAction Circle X]

/-- The actual finite union of original base regions. -/
abbrev unionSet {ι : Type*} (U : ι → Set (QuotientBase (X := X))) (t : Finset ι) :=
  ⋃ i ∈ t, U i

theorem subset_unionSet {ι : Type*} (U : ι → Set (QuotientBase (X := X)))
    (t : Finset ι) (i : ι) (hi : i ∈ t) : U i ⊆ unionSet U t := by
  intro q hq
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hq⟩⟩

variable [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- Restriction to the pieces of any finite actual chart-refined open cover
detects original relative H² classes. Empty covers and noncontractible overlaps
are included, and all required H¹ vanishing is constructed from the charts. -/
theorem finite_detect {ι : Type*} (n : ℤ) (U : ι → Set (QuotientBase (X := X)))
    (hU : ∀ i, IsOpen (U i))
    (e : ι → Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [∀ i, MemTrivializationAtlas (e i)] (hUe : ∀ i, U i ⊆ (e i).baseSet)
    (t : Finset ι) :
    ∀ (x y : RegionGroup 2 n (unionSet U t)),
      (∀ i (_hi : i ∈ t) (hUi : U i ⊆ unionSet U t),
        restriction 2 n (unionSet U t) (U i) hUi x =
          restriction 2 n (unionSet U t) (U i) hUi y) → x = y := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have heq : unionSet U ∅ = (∅ : Set (QuotientBase (X := X))) := by
      ext q
      simp [unionSet]
    rw [heq]
    intro x y _
    exact (empty_subsingleton 2 n).elim x y
  | @insert i t hit ih =>
    have heq : unionSet U (insert i t) = U i ∪ unionSet U t := by
      ext q
      simp only [unionSet, mem_iUnion, Finset.mem_insert]
      aesop
    rw [heq]
    intro x y hxy
    apply OrbitLineRegionCohomology.unique n (U i) (unionSet U t) (hU i)
      (isOpen_biUnion (fun j _ => hU j)) (e i) (inter_subset_left.trans (hUe i)) x y
    · exact hxy i (Finset.mem_insert_self i t) subset_union_left
    · apply ih (restriction 2 n (U i ∪ unionSet U t) (unionSet U t) subset_union_right x)
        (restriction 2 n (U i ∪ unionSet U t) (unionSet U t) subset_union_right y)
      intro j hj hJ
      change ((restriction 2 n (unionSet U t) (U j) hJ).comp
        (restriction 2 n (U i ∪ unionSet U t) (unionSet U t) subset_union_right)) x =
        ((restriction 2 n (unionSet U t) (U j) hJ).comp
          (restriction 2 n (U i ∪ unionSet U t) (unionSet U t) subset_union_right)) y
      rw [restriction_comp]
      exact hxy j (Finset.mem_insert_of_mem hj) (hJ.trans subset_union_right)

end IndexTheory.Index.OrbitLineFiniteClassUniqueness
