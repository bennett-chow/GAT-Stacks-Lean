/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.IntegralRelativeSubsetTransport

/-! # IntegralRelativeRegionCohomology
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralRelativeRegionCohomology
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open IntegralRelativeMayerVietoris IntegralRelativeSubsetTransport OrbitLineContractibleChart
open ComplexLocalThomClass
variable {X : Type} [TopologicalSpace X]

/-- The original inclusion of one actual region in another. -/
def inclusion (U V : Set X) (h : V ⊆ U) : C(V, U) :=
  ⟨fun p => ⟨p.val, h p.property⟩, continuous_subtype_val.subtype_mk _⟩

/-- The literal original relative cochain restriction between regions. -/
def cochainRestriction (S U V : Set X) (h : V ⊆ U) :
    integralRelativeCochains (onSubspace U S) ⟶ integralRelativeCochains (onSubspace V S) :=
  integralRelativeCochainMap (inclusion U V h) (show MapsTo (inclusion U V h)
    (onSubspace V S) (onSubspace U S) from fun _ hp => hp)

/-- Region restrictions on the original relative integral cohomology. -/
def restriction (n : ℕ) (S U V : Set X) (h : V ⊆ U) :
    integralRelativeCohomology n (onSubspace U S) →ₗ[ℤ]
      integralRelativeCohomology n (onSubspace V S) :=
  integralRelativeCohomologyMap n (inclusion U V h) (show MapsTo (inclusion U V h)
    (onSubspace V S) (onSubspace U S) from fun _ hp => hp)

theorem restriction_id (n : ℕ) (S U : Set X) : restriction n S U U Subset.rfl = LinearMap.id := by
  exact integralRelativeCohomologyMap_id n (onSubspace U S)

theorem restriction_comp (n : ℕ) (S U V W : Set X) (hV : V ⊆ U) (hW : W ⊆ V) :
    (restriction n S V W hW).comp (restriction n S U V hV) =
      restriction n S U W (hW.trans hV) := by
  exact (integralRelativeCohomologyMap_comp n (inclusion V W hW) (inclusion U V hV)
    (show MapsTo (inclusion V W hW) (onSubspace W S) (onSubspace V S) from fun _ hp => hp)
    (show MapsTo (inclusion U V hV) (onSubspace V S) (onSubspace U S) from fun _ hp => hp)).symm

/-- Pullback through the actual flattening homeomorphism, with both support
sets specified explicitly to retain the intended carrier. -/
def nestedPull (n : ℕ) (S V U : Set X) (h : U ⊆ V) :
    integralRelativeCohomology n (onSubspace U S) →ₗ[ℤ]
      integralRelativeCohomology n (onSubspace (onSubspace V U) (onSubspace V S)) :=
  integralRelativeCohomologyMap n (ContinuousMap.ofClass (nestedHomeomorph V U h))
    (show MapsTo (ContinuousMap.ofClass (nestedHomeomorph V U h))
      (onSubspace (onSubspace V U) (onSubspace V S)) (onSubspace U S) from fun _ hp => hp)

theorem nestedPull_bijective (n : ℕ) (S V U : Set X) (h : U ⊆ V) :
    Function.Bijective (nestedPull n S V U h) :=
  pairHomeomorph_bijective (nestedHomeomorph V U h)
    (onSubspace (onSubspace V U) (onSubspace V S)) (onSubspace U S)
    (fun _ hp => hp) (fun _ hp => hp) n

/-- Region restriction followed by actual flattening is the original pair
restriction to the corresponding nested subspace. -/
theorem restriction_nested (n : ℕ) (S V U : Set X) (h : U ⊆ V) :
    (nestedPull n S V U h).comp (restriction n S V U h) =
      integralRelativeCohomologyMap n (singularSubspaceInclusion (onSubspace V U))
        (show MapsTo (singularSubspaceInclusion (onSubspace V U))
          (onSubspace (onSubspace V U) (onSubspace V S)) (onSubspace V S) from fun _ hp => hp) := by
  rw [nestedPull, restriction, ← integralRelativeCohomologyMap_comp]
  rfl

end IndexTheory.Index.IntegralRelativeRegionCohomology
