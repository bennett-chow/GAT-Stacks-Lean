import IndexTheory.Topology.BoundaryFundamentalClass
import IndexTheory.DeRham.SingularSignatureTheorem

/-!
# The boundary signature of a closed manifold

When the boundary is empty, `boundarySignature o` equals the signature of the ordinary singular
cup pairing against the absolute lift of the real relative fundamental class, which satisfies
the singular fundamental-class condition.
-/
universe u

open scoped Manifold ContDiff Topology
open AlgebraicTopology

noncomputable section

namespace IndexTheory.Topology

open Set TopologicalSpace CategoryTheory Filter
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open DifferentialGeometry.Topology.SingularPair

section ClosedSignature

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [CompactSpace M]

theorem closedCupPairing_eq (o : ManifoldOrientation (𝓡∂ 4) M 4)
    (hbd : (𝓡∂ 4).boundary M = ∅)
    (x y : ssetRelativeCohomology (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2) :
    ssetCupPairing (TopCat.toSSet.obj (TopCat.of M)) (closedRealFundamentalClass o hbd)
        (ssetRelativeToAbsoluteCohomology _ 2 x) (ssetRelativeToAbsoluteCohomology _ 2 y) =
      ssetRelativeKroneckerPairing (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 4
        (ssetRelativeCohomologyCup _ 2 2 4 rfl x (ssetRelativeToAbsoluteCohomology _ 2 y))
        (realRelativeFundamentalClass (n := 3) o) := by
  calc _ = ssetKroneckerPairing (TopCat.toSSet.obj (TopCat.of M)) 4
          (ssetRelativeToAbsoluteCohomology (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 4
            (ssetRelativeCohomologyCup _ 2 2 4 rfl x (ssetRelativeToAbsoluteCohomology _ 2 y)))
          (closedRealFundamentalClass o hbd) := by
        rw [ssetRelativeToAbsoluteCohomology_cup]
        rfl
    _ = _ := by
        refine (ssetRelativeKroneckerPairing_projection
          (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 4 _ _).trans ?_
        exact congrArg _ (homologyπ_closedRealFundamentalClass o hbd)

/-- **Closed case: the boundary signature is the closed singular signature.** For a compact
oriented 4-manifold (in the `𝓡∂ 4` model) with empty boundary, `boundarySignature o` equals the
signature of IndexTheory's singular cup pairing on `H²(M; ℝ)` evaluated on the closed real
fundamental class, which satisfies `IsSingularFundamentalClass o`. -/
theorem boundarySignature_eq_singularCupPairing_signature (o : ManifoldOrientation (𝓡∂ 4) M 4)
    (hbd : (𝓡∂ 4).boundary M = ∅) :
    (boundarySignature o : ℝ) =
      (sigPos (LinearMap.BilinMap.toQuadraticMap
          (singularCupPairing (closedRealFundamentalClass o hbd))) : ℝ) -
        sigNeg (LinearMap.BilinMap.toQuadraticMap
          (singularCupPairing (closedRealFundamentalClass o hbd))) := by
  have : IsEmpty ((𝓡∂ 4).boundary M) := Set.isEmpty_coe_sort.mpr hbd
  have hsurj := relativeToAbsolute_surjective_of_isEmpty M ((𝓡∂ 4).boundary M) 2
  let P := pair (TopCat.of M) ((𝓡∂ 4).boundary M)
  let Ψ := LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hsurj)
  unfold boundarySignature
  push_cast
  apply sigPos_sub_sigNeg_eq_of_linearEquiv Ψ
  intro a b
  obtain ⟨x, rfl⟩ := LinearMap.surjective_rangeRestrict (ssetRelativeToAbsoluteCohomology P 2) a
  obtain ⟨y, rfl⟩ := LinearMap.surjective_rangeRestrict (ssetRelativeToAbsoluteCohomology P 2) b
  rw [ssetImageCupPairing_rangeRestrict]
  change ssetCupPairing (TopCat.toSSet.obj (TopCat.of M)) (closedRealFundamentalClass o hbd)
    (ssetRelativeToAbsoluteCohomology P 2 x) (ssetRelativeToAbsoluteCohomology P 2 y) = _
  exact closedCupPairing_eq o hbd x y

end ClosedSignature

end IndexTheory.Topology
