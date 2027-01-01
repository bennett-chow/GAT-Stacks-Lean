import IndexTheory.Geometry.ALESignatureFormulaUnconditional

/-!
# The canonical truncation signature is the boundary signature

For a smooth boundary atlas of the ALE truncation `K_T`, the boundary of the atlas manifold is the
frontier `∂K_T`, so the image cup pairing of `(K_T, ∂K_T)` on the canonical class
`canonicalTruncationClass` is that of the atlas manifold on its real relative fundamental class:
`truncationSignature (canonical class) = boundarySignature`.
-/

noncomputable section

open Set Filter Manifold CategoryTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Topology.SingularPair IndexTheory.DeRham

namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)

section CanonicalBoundary

variable {J : Type} [Fintype J] {Γ : J → Type} [∀ j, Group (Γ j)] [∀ j, Finite (Γ j)]
  (ρ : ∀ j, Γ j →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ j a, LinearMap.det (ρ j a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ j (a : Γ j) (x : Metric.sphere (0 : E4) 1), ρ j a (x : E4) = x → a = 1)
  {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {K : Set M}
  (e : ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × Ici (0 : ℝ))
    ≃ₜ ↥((interior K)ᶜ))

/-- **The canonical truncation signature is the boundary signature** of the atlas manifold `K_T`. -/
theorem truncationSignature_canonical_eq (hK : IsCompact K) (o : ManifoldOrientation (𝓡 4) M 4)
    (Cat : ∀ T : ℝ, Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e T)) (T : ℝ) :
    let _ := (Cat T).toChartedSpace
    let _ := (Cat T).isManifold
    let _ : CompactSpace (exteriorCollarTruncation e T) :=
      isCompact_iff_compactSpace.mp (isCompact_exteriorCollarTruncation hK e T)
    truncationSignature ρ hdet hfree e T (canonicalTruncationClass ρ hdet hfree e hK o Cat T) =
      boundarySignature ((Cat T).orientation o) := by
  intro _ _ _
  have hAB : (Homeomorph.refl (TopCat.of (exteriorCollarTruncation e T))) ''
      ((𝓡∂ 4).boundary (exteriorCollarTruncation e T)) = truncationBoundary e T := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (Topology.mem_boundary_atlas_iff (Cat T) y).mp hy
    · intro hx
      exact ⟨x, (Topology.mem_boundary_atlas_iff (Cat T) x).mpr hx, rfl⟩
  have hc : canonicalTruncationClass ρ hdet hfree e hK o Cat T =
      SSetPair.homologyMap (pairIsoOfHomeomorph (Homeomorph.refl _) hAB).hom
        (ModuleCat.of ℝ (ULift.{0} ℝ)) (2 * 2)
        (realRelativeFundamentalClass (n := 3) ((Cat T).orientation o)) := by
    rfl
  unfold truncationSignature boundarySignature
  rw [hc, sigPos_ssetImageCupPairing_homeomorph, sigNeg_ssetImageCupPairing_homeomorph]

end CanonicalBoundary

end IndexTheory
