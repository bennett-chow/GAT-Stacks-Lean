/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.IntegralRelativeRegionClassGluing
import Continuation.DeterminantThom.Topology.Homology.IntegralRelativeEmptyCohomology
import Continuation.DeterminantThom.Donor.OrbitLineRestrictedChartLowVanishing

/-! # OrbitLineRegionCohomology
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineRegionCohomology
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set Topology Bundle
open OrbitPrincipalFiber OrbitAssociatedLine OrbitLineSmallPair OrbitLineMayerVietoris
open IntegralRelativeMayerVietoris
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- Original relative integral cohomology of the native line above an actual
base region. This is an abbreviation for the literal original carrier. -/
abbrev RegionGroup (k : ℕ) (n : ℤ) (U : Set (QuotientBase (X := X))) :=
  integralRelativeCohomology k (onSubspace (totalSet n U) (puncturedTotal n))

/-- Actual pair restriction over an inclusion of original base regions. -/
def restriction (k : ℕ) (n : ℤ) (U V : Set (QuotientBase (X := X))) (h : V ⊆ U) :
    RegionGroup k n U →ₗ[ℤ] RegionGroup k n V :=
  IntegralRelativeRegionCohomology.restriction k (puncturedTotal n)
    (totalSet n U) (totalSet n V) (preimage_mono h)

theorem restriction_id (k : ℕ) (n : ℤ) (U : Set (QuotientBase (X := X))) :
    restriction k n U U Subset.rfl = LinearMap.id :=
  IntegralRelativeRegionCohomology.restriction_id k (puncturedTotal n) (totalSet n U)

theorem restriction_comp (k : ℕ) (n : ℤ) (U V W : Set (QuotientBase (X := X)))
    (hV : V ⊆ U) (hW : W ⊆ V) :
    (restriction k n V W hW).comp (restriction k n U V hV) =
      restriction k n U W (hW.trans hV) :=
  IntegralRelativeRegionCohomology.restriction_comp k (puncturedTotal n)
    (totalSet n U) (totalSet n V) (totalSet n W) (preimage_mono hV) (preimage_mono hW)

theorem empty_subsingleton (k : ℕ) (n : ℤ) :
    Subsingleton (RegionGroup k n (∅ : Set (QuotientBase (X := X)))) := by
  let : IsEmpty (totalSet (X := X) n ∅) := ⟨fun p => p.property⟩
  exact IntegralRelativeEmptyCohomology.empty_ambient (totalSet (X := X) n ∅) k
    (onSubspace (totalSet n ∅) (puncturedTotal n))

/-- Actual classes glue over a union of open base regions. The whole-overlap
restriction equality remains explicit. -/
theorem glue (k : ℕ) (n : ℤ) (A B : Set (QuotientBase (X := X)))
    (hA : IsOpen A) (hB : IsOpen B) (a : RegionGroup k n A) (b : RegionGroup k n B)
    (hab : restriction k n A (A ∩ B) inter_subset_left a =
      restriction k n B (A ∩ B) inter_subset_right b) :
    ∃ x : RegionGroup k n (A ∪ B),
      restriction k n (A ∪ B) A subset_union_left x = a ∧
        restriction k n (A ∪ B) B subset_union_right x = b :=
  IntegralRelativeRegionClassGluing.glue (puncturedTotal n) (totalSet n A) (totalSet n B)
    (hA.preimage (FiberBundle.continuous_proj ℂ (Line (X := X) n)))
    (hB.preimage (FiberBundle.continuous_proj ℂ (Line (X := X) n))) k a b hab

/-- The given actual chart constructs the overlap H¹ vanishing needed for
H² detection on a union; the chart overlap need not be contractible. -/
theorem unique (n : ℤ) (A B : Set (QuotientBase (X := X)))
    (hA : IsOpen A) (hB : IsOpen B)
    (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [MemTrivializationAtlas e] (hAB : A ∩ B ⊆ e.baseSet)
    (x y : RegionGroup 2 n (A ∪ B))
    (hAx : restriction 2 n (A ∪ B) A subset_union_left x =
      restriction 2 n (A ∪ B) A subset_union_left y)
    (hBx : restriction 2 n (A ∪ B) B subset_union_right x =
      restriction 2 n (A ∪ B) B subset_union_right y) : x = y :=
  IntegralRelativeRegionClassGluing.unique (puncturedTotal n) (totalSet n A) (totalSet n B)
    (hA.preimage (FiberBundle.continuous_proj ℂ (Line (X := X) n)))
    (hB.preimage (FiberBundle.continuous_proj ℂ (Line (X := X) n))) 1
    (OrbitLineRestrictedChartLowVanishing.zero_and_one n e (A ∩ B) hAB).2 x y hAx hBx

end IndexTheory.Index.OrbitLineRegionCohomology
