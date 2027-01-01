/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.CochainPairUniqueness
import Continuation.DeterminantThom.Topology.Homology.IntegralRelativeClassGluing

/-! # IntegralRelativeClassUniqueness
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralRelativeClassUniqueness
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set HomologicalComplex
open IntegralRelativeMayerVietoris IntegralRelativeMayerVietorisTerms
open RelativeMayerVietorisRestrictionMaps RelativeMayerVietorisOverlapMaps
universe u
variable {X : Type u} [TopologicalSpace X]

/-- Original pair restrictions detect classes in degree n + 1 when the
actual overlap relative cohomology in degree n vanishes. -/
theorem unique (S A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = univ) (n : ℕ)
    (hvan : IsZero (integralRelativeCohomology n (onSubspace (A ∩ B) S)))
    (x y : integralRelativeCohomology (n + 1) S)
    (hAx : homologyMap (restriction S A) (n + 1) x = homologyMap (restriction S A) (n + 1) y)
    (hBx : homologyMap (restriction S B) (n + 1) x = homologyMap (restriction S B) (n + 1) y) :
    x = y := by
  let : QuasiIso (comparison S A B) := comparison_quasiIso S A B hA hB hcover
  exact CochainPairUniqueness.unique (sequence S A B) (shortExact S A B)
    (comparison S A B) (middleIso S A B) (overlapIso S A B)
    (restriction S A) (restriction S B) (comparison_left S A B) (comparison_right S A B)
    n hvan x y hAx hBx

/-- Under the exact lower-degree vanishing, compatible local original
classes have one and only one global original class. -/
theorem existsUnique (S A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = univ) (n : ℕ)
    (hvan : IsZero (integralRelativeCohomology n (onSubspace (A ∩ B) S)))
    (a : integralRelativeCohomology (n + 1) (onSubspace A S))
    (b : integralRelativeCohomology (n + 1) (onSubspace B S))
    (hab : homologyMap (leftRestriction S A B) (n + 1) a =
      homologyMap (rightRestriction S A B) (n + 1) b) :
    ∃! x : integralRelativeCohomology (n + 1) S,
      homologyMap (restriction S A) (n + 1) x = a ∧
        homologyMap (restriction S B) (n + 1) x = b := by
  obtain ⟨x, hxA, hxB⟩ := IntegralRelativeClassGluing.glue S A B hA hB hcover (n + 1) a b hab
  refine ⟨x, ⟨hxA, hxB⟩, ?_⟩
  intro y hy
  exact unique S A B hA hB hcover n hvan y x (hy.1.trans hxA.symm) (hy.2.trans hxB.symm)

end IndexTheory.Index.IntegralRelativeClassUniqueness
