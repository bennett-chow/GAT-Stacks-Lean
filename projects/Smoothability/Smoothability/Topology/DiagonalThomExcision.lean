/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.DiagonalNeighborhood
public import Smoothability.Topology.RelativeCohomologyExcision
public import TauCeti.Topology.VectorBundle.EulerClass

/-! # Excision from the original diagonal pair to the tangent Thom pair

The chosen genuine neighborhood homeomorphism gives an isomorphism of the tangent Thom pair
with the diagonal neighborhood relative to its off-diagonal part. Inclusion into the original
product induces homology and cohomology isomorphisms by excision. The diagonal is closed because
the original manifold is Hausdorff, and the open neighborhood contains the entire diagonal.

Pulling an arbitrary supported class back to the tangent Thom pair and then taking its Euler
class agrees with forgetting support and restricting along the original diagonal. No global
Thom class, Thom isomorphism, Poincaré duality normalization, or Wu identity is assumed here.
-/

public section

open Bundle CategoryTheory Set TopologicalSpace TauCeti
open scoped Manifold ContDiff
noncomputable section
namespace Smoothability
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The original tangent Thom pair is isomorphic to the actual diagonal neighborhood pair. -/
@[expose] def diagonalNeighborhoodThomPairIso :
    thomPair E (TangentSpace I : M → Type) ≅
      TopPair.interPair (X := TopCat.of (M × M))
        (diagonalNeighborhood I M) (diagonal M)ᶜ :=
  TopPair.ofSubsetIso (diagonalNeighborhoodHomeomorph I M) fun p => by
    simp only [mem_zeroSectionCompl, mem_preimage, mem_compl_iff]
    exact (not_congr (diagonalNeighborhoodHomeomorph_mem_diagonal_iff I M p)).symm

/-- The pair isomorphism retains the original neighborhood homeomorphism. -/
theorem diagonalNeighborhoodThomPairIso_hom_fst_apply (p : TangentBundle I M) :
    TopPair.Hom.fst (diagonalNeighborhoodThomPairIso I M).hom p =
      diagonalNeighborhoodHomeomorph I M p := by
  erw [diagonalNeighborhoodThomPairIso, TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The genuine tangent neighborhood map into the original product relative to its diagonal
complement. -/
@[expose] def diagonalThomPairMap : thomPair E (TangentSpace I : M → Type) ⟶
    TopPair.ofSubset (X := TopCat.of (M × M)) (diagonal M)ᶜ :=
  (diagonalNeighborhoodThomPairIso I M).hom ≫
    TopPair.excisionMap (X := TopCat.of (M × M)) (diagonalNeighborhood I M) (diagonal M)ᶜ

/-- The actual map on ambient spaces is the neighborhood homeomorphism followed by inclusion. -/
theorem diagonalThomPairMap_fst_apply (p : TangentBundle I M) :
    TopPair.Hom.fst (diagonalThomPairMap I M) p =
      (diagonalNeighborhoodHomeomorph I M p).val := by
  change TopPair.Hom.fst (TopPair.excisionMap (X := TopCat.of (M × M))
      (diagonalNeighborhood I M) (diagonal M)ᶜ)
    (TopPair.Hom.fst (diagonalNeighborhoodThomPairIso I M).hom p) = _
  erw [TopPair.excisionMap_fst_apply, diagonalNeighborhoodThomPairIso_hom_fst_apply]

/-- The zero section followed by the neighborhood map is exactly the original diagonal. -/
theorem zeroSectionHom_comp_diagonalThomPairMap :
    zeroSectionHom E (TangentSpace I : M → Type) ≫ TopPair.Hom.fst (diagonalThomPairMap I M) =
      TopCat.ofHom ((ContinuousMap.id M).prodMk (.id M)) := by
  apply TopCat.ext
  intro x
  change TopPair.Hom.fst (diagonalThomPairMap I M) (zeroSectionHom E (TangentSpace I) x) = _
  erw [zeroSectionHom_apply, diagonalThomPairMap_fst_apply,
    diagonalNeighborhoodHomeomorph_zeroSection]
  rfl

variable {k : Type} [CommRing k] (R A : ModuleCat.{0} k)

/-- Excision identifies original tangent Thom homology with homology supported on the diagonal. -/
theorem isIso_singularHomologyMap_diagonalThomPairMap (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (diagonalThomPairMap I M) R n) := by
  have := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset R
    (X := TopCat.of (M × M)) (diagonalNeighborhood I M).isOpen
    isClosed_diagonal (diagonal_subset_diagonalNeighborhood I M) n
  rw [diagonalThomPairMap, TopPair.singularHomologyMap_comp]
  infer_instance

/-- With projective chain coefficients, the actual diagonal-neighborhood pullback is a
cohomology isomorphism in every degree. -/
theorem isIso_singularCohomologyMap_diagonalThomPairMap [Module.Projective k R] (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := A)
      (diagonalThomPairMap I M) n) := by
  have := isIso_relativeCohomologyMap_excision R A (X := TopCat.of (M × M))
    (diagonalNeighborhood I M).isOpen
    isClosed_diagonal (diagonal_subset_diagonalNeighborhood I M) n
  rw [diagonalThomPairMap, TopPair.singularCohomologyMap_comp]
  infer_instance

/-- The actual restriction from diagonal-supported cohomology to tangent Thom cohomology, as a
linear equivalence. -/
@[expose] def diagonalThomCohomologyEquiv [Module.Projective k R] (n : ℕ) :
    (TopPair.ofSubset (X := TopCat.of (M × M)) (diagonal M)ᶜ).singularCohomology R k A n ≃ₗ[k]
      (thomPair E (TangentSpace I : M → Type)).singularCohomology R k A n := by
  have := isIso_singularCohomologyMap_diagonalThomPairMap I M R A n
  exact (asIso (TopPair.singularCohomologyMap (diagonalThomPairMap I M) n)).toLinearEquiv

/-- The equivalence applies the original relative singular cohomology map. -/
theorem diagonalThomCohomologyEquiv_apply [Module.Projective k R] (n : ℕ)
    (u : (TopPair.ofSubset (X := TopCat.of (M × M))
      (diagonal M)ᶜ).singularCohomology R k A n) :
    diagonalThomCohomologyEquiv I M R A n u =
      TopPair.singularCohomologyMap (diagonalThomPairMap I M) n u := rfl

/-- Taking Euler classes after neighborhood pullback equals forgetting support and restricting
along the original diagonal. This holds before any Thom class is chosen. -/
theorem eulerClass_diagonalThomPairMap (n : ℕ) :
    TopPair.singularCohomologyMap (diagonalThomPairMap I M) n ≫
        eulerClass R k A E (TangentSpace I : M → Type) n =
      (TopPair.ofSubset (X := TopCat.of (M × M)) (diagonal M)ᶜ).singularCohomologyπ R k A n ≫
        TopCat.singularCohomologyMap (TopCat.ofHom ((ContinuousMap.id M).prodMk (.id M))) n := by
  have hπ := TopPair.singularCohomologyπ_naturality (R := R) (k := k) (M := A)
    (diagonalThomPairMap I M) n
  rw [eulerClass_def, ← Category.assoc, ← hπ, Category.assoc]
  congr 1
  exact (TopCat.singularCohomologyMap_comp (R := R) (k := k) (M := A)
    (zeroSectionHom E (TangentSpace I : M → Type))
    (TopPair.Hom.fst (diagonalThomPairMap I M)) n).symm.trans
      (congrArg (fun f => TopCat.singularCohomologyMap (R := R) (k := k) (M := A) f n)
        (zeroSectionHom_comp_diagonalThomPairMap I M))

/-- Every tangent relative class has a diagonal-supported lift whose absolute diagonal
restriction is exactly its original Euler class. -/
theorem diagonalThomCohomologyEquiv_symm_euler [Module.Projective k R] (n : ℕ)
    (u : (thomPair E (TangentSpace I : M → Type)).singularCohomology R k A n) :
    TopCat.singularCohomologyMap (TopCat.ofHom ((ContinuousMap.id M).prodMk (.id M))) n
      ((TopPair.ofSubset (X := TopCat.of (M × M)) (diagonal M)ᶜ).singularCohomologyπ R k A n
        ((diagonalThomCohomologyEquiv I M R A n).symm u)) =
      eulerClass R k A E (TangentSpace I : M → Type) n u := by
  have he := ConcreteCategory.congr_hom (eulerClass_diagonalThomPairMap I M R A n)
    ((diagonalThomCohomologyEquiv I M R A n).symm u)
  simp only [ConcreteCategory.comp_apply] at he
  rw [← diagonalThomCohomologyEquiv_apply, LinearEquiv.apply_symm_apply] at he
  exact he.symm

end Smoothability
