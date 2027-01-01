/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Donor.OrbitLineConvexTransitionThom
import Continuation.DeterminantThom.Donor.OrbitLineFiniteClassUniqueness
import Continuation.DeterminantThom.Topology.ComplexFourConvexCover

/-! # OrbitLineWholeOverlapThom
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineWholeOverlapThom
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine
open OrbitLineRegionCohomology OrbitLineFiniteClassUniqueness
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- The existing normalized chart classes agree on their ENTIRE actual overlap.
Four open convex scalar regions give a finite cover regardless of the topology
of the overlap. Genuine scalar homotopies prove equality on each region;
finite H2 detection, with constructed overlap H1 vanishing, proves equality
on the whole overlap. No compactness or good-cover premise occurs. -/
theorem whole_overlap (n : ℤ)
    (e d : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [MemTrivializationAtlas e] [MemTrivializationAtlas d] :
    restriction 2 n e.baseSet (e.baseSet ∩ d.baseSet) inter_subset_left
        (OrbitLineLocalThom.localClass n e) =
      restriction 2 n d.baseSet (e.baseSet ∩ d.baseSet) inter_subset_right
        (OrbitLineLocalThom.localClass n d) := by
  classical
  let V := e.baseSet ∩ d.baseSet
  let U : Fin 4 → Set (QuotientBase (X := X)) := fun i =>
    V ∩ OrbitLineTransitionScalar.scalar n e d ⁻¹' ComplexFourConvexCover.region i
  have hU (i : Fin 4) : IsOpen (U i) :=
    (OrbitLineTransitionScalar.scalar_continuousOn n e d).isOpen_inter_preimage
      (e.open_baseSet.inter d.open_baseSet) (ComplexFourConvexCover.region_open i)
  have hsub (i : Fin 4) : U i ⊆ e.baseSet := fun _ h => h.1.1
  have hcover : unionSet U Finset.univ = V := by
    ext q
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      obtain ⟨_, hi⟩ := mem_iUnion.mp hi
      exact hi.1
    · intro hq
      obtain ⟨i, hi⟩ := ComplexFourConvexCover.exists_region
        (OrbitLineTransitionScalar.scalar n e d q)
        (OrbitLineTransitionScalar.scalar_ne_zero n e d q hq)
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_univ i, ⟨hq, hi⟩⟩⟩
  have hdetect := finite_detect n U hU (fun _ => e) hsub Finset.univ
  rw [hcover] at hdetect
  apply hdetect
  intro i _hi hUi
  rw [← LinearMap.comp_apply, restriction_comp,
    ← LinearMap.comp_apply, restriction_comp]
  exact OrbitLineConvexTransitionThom.restriction_eq_of_convex_scalar n e d (U i)
    (hUi.trans inter_subset_left) (hUi.trans inter_subset_right)
    (ComplexFourConvexCover.region i) (ComplexFourConvexCover.region_convex i)
    (ComplexFourConvexCover.zero_not_mem i) (fun _ h => h.2)
    (ComplexFourConvexCover.center i) (ComplexFourConvexCover.center_mem i)

end IndexTheory.Index.OrbitLineWholeOverlapThom
