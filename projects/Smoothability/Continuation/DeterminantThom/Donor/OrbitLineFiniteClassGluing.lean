/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Donor.OrbitLineFiniteClassUniqueness

/-! # OrbitLineFiniteClassGluing
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineFiniteClassGluing
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set Topology Bundle
open OrbitPrincipalFiber OrbitAssociatedLine OrbitLineRegionCohomology
  OrbitLineFiniteClassUniqueness
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- Pairwise compatible original classes on a finite family of actual open
chart regions produce a class on their entire union. The induction proves
whole-overlap compatibility using finite restriction detection, rather than
assuming that fiberwise equality is enough. -/
theorem finite_glue {ι : Type*} (n : ℤ) (U : ι → Set (QuotientBase (X := X)))
    (hU : ∀ i, IsOpen (U i))
    (e : ι → Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [∀ i, MemTrivializationAtlas (e i)] (hUe : ∀ i, U i ⊆ (e i).baseSet)
    (a : ∀ i, RegionGroup 2 n (U i)) (t : Finset ι) :
    (∀ i ∈ t, ∀ j ∈ t,
      restriction 2 n (U i) (U i ∩ U j) inter_subset_left (a i) =
        restriction 2 n (U j) (U i ∩ U j) inter_subset_right (a j)) →
    ∃ x : RegionGroup 2 n (unionSet U t),
      ∀ i (_hi : i ∈ t) (hUi : U i ⊆ unionSet U t),
        restriction 2 n (unionSet U t) (U i) hUi x = a i := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨0, ?_⟩
    intro i hi
    simp at hi
  | @insert i t hit ih =>
    intro hab
    obtain ⟨x, hx⟩ := ih (fun j hj k hk => hab j (Finset.mem_insert_of_mem hj)
      k (Finset.mem_insert_of_mem hk))
    have heq : unionSet U (insert i t) = U i ∪ unionSet U t := by
      ext q
      simp only [unionSet, mem_iUnion, Finset.mem_insert]
      aesop
    rw [heq]
    have hT : IsOpen (unionSet U t) := isOpen_biUnion (fun j _ => hU j)
    have hagree : restriction 2 n (U i) (U i ∩ unionSet U t) inter_subset_left (a i) =
        restriction 2 n (unionSet U t) (U i ∩ unionSet U t) inter_subset_right x := by
      let W := fun j => U i ∩ U j
      have hW : ∀ j, IsOpen (W j) := fun j => (hU i).inter (hU j)
      have hWe : ∀ j, W j ⊆ (e i).baseSet := fun _ => inter_subset_left.trans (hUe i)
      have hC : unionSet W t = U i ∩ unionSet U t := by
        ext q
        simp only [unionSet, W, mem_iUnion, mem_inter_iff]
        aesop
      have hd := finite_detect n W hW (fun _ => e i) hWe t
      rw [hC] at hd
      apply hd
      intro j hj hJ
      change ((restriction 2 n (U i ∩ unionSet U t) (W j) hJ).comp
        (restriction 2 n (U i) (U i ∩ unionSet U t) inter_subset_left)) (a i) =
        ((restriction 2 n (U i ∩ unionSet U t) (W j) hJ).comp
          (restriction 2 n (unionSet U t) (U i ∩ unionSet U t) inter_subset_right)) x
      rw [restriction_comp, restriction_comp]
      have hh := congrArg (restriction 2 n (U j) (W j) inter_subset_right)
        (hx j hj (subset_unionSet U t j hj))
      change ((restriction 2 n (U j) (W j) inter_subset_right).comp
        (restriction 2 n (unionSet U t) (U j) (subset_unionSet U t j hj))) x =
        restriction 2 n (U j) (W j) inter_subset_right (a j) at hh
      rw [restriction_comp] at hh
      exact (hab i (Finset.mem_insert_self i t) j (Finset.mem_insert_of_mem hj)).trans hh.symm
    obtain ⟨y, hyA, hyT⟩ := OrbitLineRegionCohomology.glue 2 n (U i) (unionSet U t)
      (hU i) hT (a i) x hagree
    refine ⟨y, ?_⟩
    intro j hj hJ
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hyA
    · have h := congrArg (restriction 2 n (unionSet U t) (U j) (subset_unionSet U t j hj)) hyT
      change ((restriction 2 n (unionSet U t) (U j) (subset_unionSet U t j hj)).comp
        (restriction 2 n (U i ∪ unionSet U t) (unionSet U t) subset_union_right)) y =
        restriction 2 n (unionSet U t) (U j) (subset_unionSet U t j hj) x at h
      rw [restriction_comp] at h
      exact h.trans (hx j hj (subset_unionSet U t j hj))

/-- The resulting class is unique on the original union, with actual chart
geometry supplying every overlap vanishing requirement. -/
theorem finite_existsUnique {ι : Type*} (n : ℤ) (U : ι → Set (QuotientBase (X := X)))
    (hU : ∀ i, IsOpen (U i))
    (e : ι → Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [∀ i, MemTrivializationAtlas (e i)] (hUe : ∀ i, U i ⊆ (e i).baseSet)
    (a : ∀ i, RegionGroup 2 n (U i)) (t : Finset ι)
    (hab : ∀ i ∈ t, ∀ j ∈ t,
      restriction 2 n (U i) (U i ∩ U j) inter_subset_left (a i) =
        restriction 2 n (U j) (U i ∩ U j) inter_subset_right (a j)) :
    ∃! x : RegionGroup 2 n (unionSet U t),
      ∀ i (_hi : i ∈ t) (hUi : U i ⊆ unionSet U t),
        restriction 2 n (unionSet U t) (U i) hUi x = a i := by
  obtain ⟨x, hx⟩ := finite_glue n U hU e hUe a t hab
  refine ⟨x, hx, ?_⟩
  intro y hy
  exact finite_detect n U hU e hUe t y x
    (fun i hi hUi => (hy i hi hUi).trans (hx i hi hUi).symm)

end IndexTheory.Index.OrbitLineFiniteClassGluing
