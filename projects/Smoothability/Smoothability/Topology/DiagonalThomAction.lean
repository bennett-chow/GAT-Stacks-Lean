/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.DiagonalThomExcision
public import Smoothability.Topology.RelativeCup

/-! # Equal projection actions on original diagonal-supported cohomology

The two projections are homotopic after pullback to the original tangent neighborhood: rescale
the actual tangent vector from zero to itself and use the second coordinate of the neighborhood
map. Naturality of the relative cup product and injectivity of excision then show that the two
projection actions agree on every diagonal-supported class, over any commutative coefficient
ring. No Thom class, cohomology basis or Poincaré duality normalization is assumed.
-/

public section

open Bundle CategoryTheory TauCeti
open scoped Manifold ContDiff
noncomputable section
namespace Smoothability
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Rescaling the actual tangent vector gives a homotopy between the two original product
projections on the tangent neighborhood. -/
@[expose] def diagonalThomProjectionHomotopy :
    TopCat.Homotopy
      (TopPair.Hom.fst (diagonalThomPairMap I M) ≫ TopCat.ofHom ContinuousMap.fst)
      (TopPair.Hom.fst (diagonalThomPairMap I M) ≫ TopCat.ofHom ContinuousMap.snd) where
  toFun q := (TopPair.Hom.fst (diagonalThomPairMap I M)
    (TotalSpace.mk q.2.proj ((q.1 : ℝ) • q.2.2))).2
  continuous_toFun := by
    have hs : Continuous (fun q : unitInterval × TangentBundle I M =>
        TotalSpace.mk q.2.proj ((q.1 : ℝ) • q.2.2)) :=
      (continuous_subtype_val.comp continuous_fst).smul_totalSpace continuous_snd
    exact continuous_snd.comp
      ((TopPair.Hom.fst (diagonalThomPairMap I M)).hom.continuous.comp hs)
  map_zero_left p := by
    change (TopPair.Hom.fst (diagonalThomPairMap I M)
      (TotalSpace.mk p.proj ((0 : ℝ) • p.2))).2 = _
    rw [zero_smul, diagonalThomPairMap_fst_apply]
    change (diagonalNeighborhoodHomeomorph I M
      (zeroSection E (TangentSpace I) p.proj)).val.2 = _
    rw [diagonalNeighborhoodHomeomorph_zeroSection]
    change p.proj = (TopPair.Hom.fst (diagonalThomPairMap I M) p).1
    exact (diagonalNeighborhoodHomeomorph_fst I M p).symm.trans
      (congrArg Prod.fst (diagonalThomPairMap_fst_apply I M p)).symm
  map_one_left p := by
    change (TopPair.Hom.fst (diagonalThomPairMap I M)
      (TotalSpace.mk p.proj ((1 : ℝ) • p.2))).2 = _
    rw [one_smul]
    rfl

variable (k : Type) [CommRing k]

/-- The two projection pullbacks agree after restriction to the original tangent neighborhood. -/
theorem diagonalThomPairMap_cohomology_fst_eq_snd (n : ℕ) :
    TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
        (TopCat.ofHom (ContinuousMap.fst : C(M × M, M))) n ≫
      TopCat.singularCohomologyMap (TopPair.Hom.fst (diagonalThomPairMap I M)) n =
    TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.snd : C(M × M, M))) n ≫
      TopCat.singularCohomologyMap (TopPair.Hom.fst (diagonalThomPairMap I M)) n := by
  exact (TopCat.singularCohomologyMap_comp (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) (TopPair.Hom.fst (diagonalThomPairMap I M))
    (TopCat.ofHom (ContinuousMap.fst : C(M × M, M))) n).symm.trans
      (((diagonalThomProjectionHomotopy I M).congr_singularCohomologyMap
        (ModuleCat.of k k) k (ModuleCat.of k k) n).trans
        (TopCat.singularCohomologyMap_comp (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k k) (TopPair.Hom.fst (diagonalThomPairMap I M))
          (TopCat.ofHom (ContinuousMap.snd : C(M × M, M))) n))

include I in
/-- The actual relative cup actions of the two projections agree on every class supported on the
original diagonal, in every degree and over any commutative coefficient ring. -/
theorem relativeSingularCup_diagonal_fst_eq_snd (p q n : ℕ) (h : p + q = n)
    (u : (TopPair.ofSubset (X := TopCat.of (M × M)) (Set.diagonal M)ᶜ).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (a : (TopCat.of M).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q) :
    relativeSingularCup k (TopPair.ofSubset (X := TopCat.of (M × M)) (Set.diagonal M)ᶜ)
      p q n h u (TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.fst : C(M × M, M))) q a) =
    relativeSingularCup k (TopPair.ofSubset (X := TopCat.of (M × M)) (Set.diagonal M)ᶜ)
      p q n h u (TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.snd : C(M × M, M))) q a) := by
  let P := thomPair E (TangentSpace I : M → Type)
  let f := diagonalThomPairMap I M
  let e := diagonalThomCohomologyEquiv I M (ModuleCat.of k k) (ModuleCat.of k k) n
  let b₁ := TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) (TopCat.ofHom (ContinuousMap.fst : C(M × M, M))) q a
  let b₂ := TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) (TopCat.ofHom (ContinuousMap.snd : C(M × M, M))) q a
  have he := ConcreteCategory.congr_hom (diagonalThomPairMap_cohomology_fst_eq_snd I M k q) a
  have hL := relativeSingularCup_naturality k P f p q n h u b₁
  have hR := relativeSingularCup_naturality k P f p q n h u b₂
  apply e.injective
  exact (diagonalThomCohomologyEquiv_apply I M (ModuleCat.of k k) (ModuleCat.of k k) n _).trans
    (hL.symm.trans ((congrArg (relativeSingularCup k P p q n h
      (TopPair.singularCohomologyMap f p u)) he).trans
        (hR.trans (diagonalThomCohomologyEquiv_apply I M
          (ModuleCat.of k k) (ModuleCat.of k k) n _).symm)))

include I in
/-- After forgetting support, the original cup products with the two projection pullbacks
still agree, for every diagonal-supported class. -/
theorem singularModuleCup_diagonal_fst_eq_snd (p q n : ℕ) (h : p + q = n)
    (u : (TopPair.ofSubset (X := TopCat.of (M × M)) (Set.diagonal M)ᶜ).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (a : singularModuleCohomology k q M) :
    singularModuleCup k p q n h
      ((TopPair.ofSubset (X := TopCat.of (M × M)) (Set.diagonal M)ᶜ).singularCohomologyπ
        (ModuleCat.of k k) k (ModuleCat.of k k) p u)
      (singularModuleCohomologyMap k q (ContinuousMap.fst : C(M × M, M)) a) =
    singularModuleCup k p q n h
      ((TopPair.ofSubset (X := TopCat.of (M × M)) (Set.diagonal M)ᶜ).singularCohomologyπ
        (ModuleCat.of k k) k (ModuleCat.of k k) p u)
      (singularModuleCohomologyMap k q (ContinuousMap.snd : C(M × M, M)) a) := by
  have he := congrArg
    ((TopPair.ofSubset (X := TopCat.of (M × M)) (Set.diagonal M)ᶜ).singularCohomologyπ
      (ModuleCat.of k k) k (ModuleCat.of k k) n)
    (relativeSingularCup_diagonal_fst_eq_snd I M k p q n h u a)
  let Q := TopPair.ofSubset (X := TopCat.of (M × M)) (Set.diagonal M)ᶜ
  have hL := relativeSingularCup_absolute k Q p q n h u
    (singularModuleCohomologyMap k q (ContinuousMap.fst : C(M × M, M)) a)
  have hR := relativeSingularCup_absolute k Q p q n h u
    (singularModuleCohomologyMap k q (ContinuousMap.snd : C(M × M, M)) a)
  exact hL.symm.trans (he.trans hR)

end Smoothability
