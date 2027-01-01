/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Donor.OrbitLineWholeOverlapThom
import Continuation.DeterminantThom.Donor.OrbitLineCompatibleChartThom

/-! # OrbitLineGlobalThomConstruction
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineGlobalThomConstruction
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine DifferentialGeometry.Topology
open OrbitLineRegionCohomology OrbitLineFiniteClassUniqueness OrbitLineGlobalClassGluing
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- Genuine global normalized Thom class from a supplied finite cover by
actual principal charts. All whole-overlap compatibility is PROVED. -/
theorem finite_existsUnique {ι : Type*} (n : ℤ)
    (e : ι → Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [∀ i, MemTrivializationAtlas (e i)] (t : Finset ι)
    (hcover : unionSet (fun i => (e i).baseSet) t = univ) :
    ∃! τ : integralRelativeCohomology 2 (OrbitLineSmallPair.puncturedTotal (X := X) n),
      OrbitLineThomNormalization.IsNormalized n τ ∧
        ∀ i, globalRestriction 2 n (e i).baseSet τ = OrbitLineLocalThom.localClass n (e i) :=
  OrbitLineCompatibleChartThom.from_whole_chart_compatibility n e t hcover
    (fun i j => OrbitLineWholeOverlapThom.whole_overlap n (e i) (e j))

/-- Compactness constructs the finite genuine chart cover. There is no class
compatibility or global-class premise. Uniqueness is stated with the actual
chart restriction property, not claimed from fiberwise normalization alone. -/
theorem compact_existsUnique [CompactSpace (QuotientBase (X := X))] (n : ℤ) :
    let e := fun q : QuotientBase (X := X) => trivializationAt Circle (Fiber (X := X)) q
    ∃! τ : integralRelativeCohomology 2 (OrbitLineSmallPair.puncturedTotal (X := X) n),
      OrbitLineThomNormalization.IsNormalized n τ ∧
        ∀ q, globalRestriction 2 n (e q).baseSet τ = OrbitLineLocalThom.localClass n (e q) :=
  OrbitLineCompatibleChartThom.compact_from_whole_canonical_compatibility n
    (fun q r => OrbitLineWholeOverlapThom.whole_overlap n
      (trivializationAt Circle (Fiber (X := X)) q)
      (trivializationAt Circle (Fiber (X := X)) r))

/-- The actual original global relative class, chosen from the proved
existence theorem and uniquely characterized by its chart restrictions. -/
def thomClass [CompactSpace (QuotientBase (X := X))] (n : ℤ) :
    integralRelativeCohomology 2 (OrbitLineSmallPair.puncturedTotal (X := X) n) :=
  Classical.choose (compact_existsUnique (X := X) n)

theorem thomClass_normalized [CompactSpace (QuotientBase (X := X))] (n : ℤ) :
    OrbitLineThomNormalization.IsNormalized (X := X) n (thomClass (X := X) n) :=
  (Classical.choose_spec (compact_existsUnique (X := X) n)).1.1

theorem thomClass_canonical_restriction [CompactSpace (QuotientBase (X := X))]
    (n : ℤ) (q : QuotientBase (X := X)) :
    globalRestriction 2 n (trivializationAt Circle (Fiber (X := X)) q).baseSet (thomClass n) =
      OrbitLineLocalThom.localClass n (trivializationAt Circle (Fiber (X := X)) q) :=
  (Classical.choose_spec (compact_existsUnique (X := X) n)).1.2 q

end IndexTheory.Index.OrbitLineGlobalThomConstruction
