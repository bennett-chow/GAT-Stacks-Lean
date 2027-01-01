/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.CochainPairGluing
import Continuation.DeterminantThom.Topology.Homology.RelativeMayerVietorisOverlapMaps

/-! # IntegralRelativeClassGluing
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralRelativeClassGluing
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set HomologicalComplex
open IntegralRelativeMayerVietoris IntegralRelativeMayerVietorisTerms
open RelativeMayerVietorisRestrictionMaps RelativeMayerVietorisOverlapMaps
universe u
variable {X : Type u} [TopologicalSpace X]

/-- Two original relative integral cohomology classes agreeing on the WHOLE
overlap glue to a class of the original pair. No good-cover, finite model,
chosen extension class or maximal-domain assumption is used. -/
theorem glue (S A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = univ) (n : ℕ)
    (a : integralRelativeCohomology n (onSubspace A S))
    (b : integralRelativeCohomology n (onSubspace B S))
    (hab : homologyMap (leftRestriction S A B) n a =
      homologyMap (rightRestriction S A B) n b) :
    ∃ x : integralRelativeCohomology n S,
      homologyMap (restriction S A) n x = a ∧
        homologyMap (restriction S B) n x = b := by
  let : QuasiIso (comparison S A B) := comparison_quasiIso S A B hA hB hcover
  exact CochainPairGluing.glue (sequence S A B) (shortExact S A B)
    (comparison S A B) (middleIso S A B) (overlapIso S A B)
    (restriction S A) (restriction S B) (leftRestriction S A B) (rightRestriction S A B)
    (comparison_left S A B) (comparison_right S A B) (difference_identification S A B)
    n a b hab

/-- The same result stated solely in the original relative-cohomology
pullback API, without exposing the auxiliary kernel model. -/
theorem glue_original (S A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = univ) (n : ℕ)
    (a : integralRelativeCohomology n (onSubspace A S))
    (b : integralRelativeCohomology n (onSubspace B S))
    (hab : integralRelativeCohomologyMap n (leftMap A B) (show MapsTo (leftMap A B)
        (onSubspace (A ∩ B) S) (onSubspace A S) from fun _ h => h) a =
      integralRelativeCohomologyMap n (rightMap A B) (show MapsTo (rightMap A B)
        (onSubspace (A ∩ B) S) (onSubspace B S) from fun _ h => h) b) :
    ∃ x : integralRelativeCohomology n S,
      integralRelativeCohomologyMap n (singularSubspaceInclusion A)
        (show MapsTo (singularSubspaceInclusion A) (onSubspace A S) S from fun _ h => h) x = a ∧
      integralRelativeCohomologyMap n (singularSubspaceInclusion B)
        (show MapsTo (singularSubspaceInclusion B) (onSubspace B S) S from fun _ h => h) x = b :=
  glue S A B hA hB hcover n a b hab

end IndexTheory.Index.IntegralRelativeClassGluing
