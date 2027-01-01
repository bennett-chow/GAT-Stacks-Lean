import DifferentialGeometry.Topology.Homology.Relative.ManifoldBoundary
import IndexTheory.Topology.SingularRelativeHomology
import IndexTheory.DeRham.SSetRelativeKronecker

/-! # Finite-dimensional relative cohomology of compact manifolds with boundary

The field-coefficient finite-type theorem transfers to the canonical simplicial-pair model.
Real relative cohomology and its image in absolute cohomology are therefore finite-dimensional.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary IndexTheory.DeRham

namespace DifferentialGeometry.Homology

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [CompactSpace M]

/-- Relative homology is finite-dimensional for a clopen union of boundary components. -/
theorem finiteDimensional_singularRelativeHomology_boundary_subset
    (B : Set M) (hB : B ⊆ (𝓡∂ n).boundary M)
    (hclopen : IsClopen (((↑) : BoundaryManifold (𝓡∂ n) M → M) ⁻¹' B))
    (K : Type) [Field K] (k : ℕ) :
    FiniteDimensional K ((Topology.SingularPair.pair (TopCat.of M) B).homology
      (C := ModuleCat.{0} K) (ModuleCat.of K (ULift.{0} K)) k) := by
  let : FiniteDimensional K
      (relativeHomology (TopCat.of M) B (ModuleCat.of K K) k) :=
    (finiteHomologyType_relative_boundary_subset B hB hclopen K).1 k
  let e : ModuleCat.of K K ≅ ModuleCat.of K (ULift.{0} K) :=
    (ULift.moduleEquiv : ULift.{0} K ≃ₗ[K] K).symm.toModuleIso
  let eH := (relativeHomologyCoefficientIso (X := TopCat.of M) (s := B)
      (R := ModuleCat.of K K) e k) ≪≫
    relativeHomologySingularPairIso (TopCat.of M) B (ModuleCat.of K (ULift.{0} K)) k
  exact eH.toLinearEquiv.finiteDimensional

/-- Real relative cohomology is finite-dimensional for a clopen union of boundary components. -/
theorem finiteDimensional_singularRelativeCohomology_boundary_subset
    (B : Set M) (hB : B ⊆ (𝓡∂ n).boundary M)
    (hclopen : IsClopen (((↑) : BoundaryManifold (𝓡∂ n) M → M) ⁻¹' B)) (k : ℕ) :
    FiniteDimensional ℝ (ssetRelativeCohomology (Topology.SingularPair.pair (TopCat.of M) B) k) := by
  let := finiteDimensional_singularRelativeHomology_boundary_subset B hB hclopen ℝ k
  exact (ssetRelativeKroneckerPairingEquiv
    (Topology.SingularPair.pair (TopCat.of M) B) k).symm.finiteDimensional

/-- The image of real relative cohomology in absolute cohomology is finite-dimensional. -/
theorem finiteDimensional_singularRelativeCohomologyImage_boundary_subset
    (B : Set M) (hB : B ⊆ (𝓡∂ n).boundary M)
    (hclopen : IsClopen (((↑) : BoundaryManifold (𝓡∂ n) M → M) ⁻¹' B)) (k : ℕ) :
    FiniteDimensional ℝ
      (ssetRelativeToAbsoluteCohomology (Topology.SingularPair.pair (TopCat.of M) B) k).range := by
  let := finiteDimensional_singularRelativeCohomology_boundary_subset B hB hclopen k
  infer_instance

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] in
private theorem isClopen_boundary_preimage :
    IsClopen (((↑) : BoundaryManifold (𝓡∂ n) M → M) ⁻¹' (𝓡∂ n).boundary M) := by
  have h : (((↑) : BoundaryManifold (𝓡∂ n) M → M) ⁻¹' (𝓡∂ n).boundary M) = Set.univ := by
    ext x
    exact iff_true_intro x.property
  rw [h]
  exact isClopen_univ

/-- The relative homology of a compact manifold modulo its whole boundary is finite-dimensional. -/
theorem finiteDimensional_singularRelativeHomology_boundary (K : Type) [Field K] (k : ℕ) :
    FiniteDimensional K ((Topology.SingularPair.pair (TopCat.of M) ((𝓡∂ n).boundary M)).homology
      (C := ModuleCat.{0} K) (ModuleCat.of K (ULift.{0} K)) k) :=
  finiteDimensional_singularRelativeHomology_boundary_subset _ Subset.rfl
    isClopen_boundary_preimage K k

/-- The real cohomology of a compact manifold modulo its whole boundary is finite-dimensional. -/
theorem finiteDimensional_singularRelativeCohomology_boundary (k : ℕ) :
    FiniteDimensional ℝ
      (ssetRelativeCohomology (Topology.SingularPair.pair (TopCat.of M) ((𝓡∂ n).boundary M)) k) :=
  finiteDimensional_singularRelativeCohomology_boundary_subset _ Subset.rfl
    isClopen_boundary_preimage k

/-- The image used by the middle-dimensional relative cup pairing is finite-dimensional. -/
theorem finiteDimensional_singularRelativeCohomologyImage_boundary (k : ℕ) :
    FiniteDimensional ℝ
      (ssetRelativeToAbsoluteCohomology
        (Topology.SingularPair.pair (TopCat.of M) ((𝓡∂ n).boundary M)) k).range :=
  finiteDimensional_singularRelativeCohomologyImage_boundary_subset _ Subset.rfl
    isClopen_boundary_preimage k

end DifferentialGeometry.Homology
