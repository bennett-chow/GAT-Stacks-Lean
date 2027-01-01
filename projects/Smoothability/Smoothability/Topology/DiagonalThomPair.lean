/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.DiagonalNormalBundle
public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic

/-! # The diagonal normal and tangent Thom pairs

The explicit normal-bundle homeomorphism preserves both the zero section and its complement.
It therefore induces an isomorphism of the actual relative pairs. The fibre inclusion diagrams
commute in both directions, retaining the original quotient normal bundle and tangent bundle.
-/

public section
noncomputable section
open Bundle CategoryTheory TauCeti
open scoped Manifold ContDiff

namespace Smoothability
section Pair
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
  {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The actual diagonal normal-bundle homeomorphism induces an isomorphism of Thom pairs. -/
@[expose] def diagonalNormalThomPairIso :
    thomPair E (fun x => (diagonalSmoothEmbedding I M (n := 1)).NormalSpace x one_ne_zero) ≅
      thomPair E (TangentSpace I : M → Type) :=
  TopPair.ofSubsetIso (diagonalNormalBundleHomeomorph I M) fun p => by
    simp only [mem_zeroSectionCompl, diagonalNormalBundleHomeomorph_apply]
    exact (diagonalNormalSpaceEquiv I M one_ne_zero p.proj).map_ne_zero_iff.symm

/-- The forward pair map retains the original total-space homeomorphism. -/
theorem diagonalNormalThomPairIso_hom_fst_apply
    (p : TotalSpace E (fun x =>
      (diagonalSmoothEmbedding I M (n := 1)).NormalSpace x one_ne_zero)) :
    TopPair.Hom.fst (diagonalNormalThomPairIso I M).hom p =
      diagonalNormalBundleHomeomorph I M p := by
  erw [diagonalNormalThomPairIso, TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The inverse pair map retains the inverse of the original total-space homeomorphism. -/
theorem diagonalNormalThomPairIso_inv_fst_apply (p : TangentBundle I M) :
    TopPair.Hom.fst (diagonalNormalThomPairIso I M).inv p =
      (diagonalNormalBundleHomeomorph I M).symm p := by
  erw [diagonalNormalThomPairIso, TopPair.ofSubsetIso_inv, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The actual fibrewise normal quotient equivalence induces an isomorphism of local Thom pairs. -/
@[expose] def diagonalNormalFiberPairIso (x : M) :
    TopPair.ofSubset
      (X := TopCat.of ((diagonalSmoothEmbedding I M (n := 1)).NormalSpace x one_ne_zero))
        ({0}ᶜ : Set ((diagonalSmoothEmbedding I M (n := 1)).NormalSpace x one_ne_zero)) ≅
      TopPair.ofSubset (X := TopCat.of (TangentSpace I x)) ({0}ᶜ : Set (TangentSpace I x)) :=
  TopPair.ofSubsetIso (diagonalNormalSpaceEquiv I M one_ne_zero x).toHomeomorph
    fun _ => (diagonalNormalSpaceEquiv I M one_ne_zero x).map_ne_zero_iff.symm

/-- On a normal vector, the fibre pair map is the original normal-space equivalence. -/
theorem diagonalNormalFiberPairIso_hom_fst_apply (x : M)
    (v : (diagonalSmoothEmbedding I M (n := 1)).NormalSpace x one_ne_zero) :
    TopPair.Hom.fst (diagonalNormalFiberPairIso I M x).hom v =
      diagonalNormalSpaceEquiv I M one_ne_zero x v := by
  erw [diagonalNormalFiberPairIso, TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- On a tangent vector, the inverse fibre map takes its original normal class. -/
theorem diagonalNormalFiberPairIso_inv_fst_apply (x : M) (v : TangentSpace I x) :
    TopPair.Hom.fst (diagonalNormalFiberPairIso I M x).inv v =
      (diagonalNormalSpaceEquiv I M one_ne_zero x).symm v := by
  erw [diagonalNormalFiberPairIso, TopPair.ofSubsetIso_inv, TopPair.ofSubsetMap_fst_apply]
  rfl

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]

/-- The diagonal's normal spaces carry the inherited quotient normal-bundle atlas. -/
instance diagonalNormalFiberBundle :
    FiberBundle E (fun x =>
      (diagonalSmoothEmbedding I M (n := 1)).NormalSpace x one_ne_zero) :=
  (diagonalSmoothEmbedding I M (n := 1)).normalSpaceFiberBundle one_ne_zero
    (by rw [Module.finrank_prod]; omega)

/-- The inherited normal atlas is linear on the actual quotient fibres. -/
instance diagonalNormalVectorBundle :
    VectorBundle 𝕜 E (fun x =>
      (diagonalSmoothEmbedding I M (n := 1)).NormalSpace x one_ne_zero) :=
  (diagonalSmoothEmbedding I M (n := 1)).normalSpaceVectorBundle one_ne_zero
    (by rw [Module.finrank_prod]; omega)

/-- Restriction to an original normal fibre commutes with the forward Thom-pair isomorphism. -/
theorem fiberThomPairMap_comp_diagonalNormalThomPairIso_hom (x : M) :
    fiberThomPairMap E (fun x =>
        (diagonalSmoothEmbedding I M (n := 1)).NormalSpace x one_ne_zero) x ≫
        (diagonalNormalThomPairIso I M).hom =
      (diagonalNormalFiberPairIso I M x).hom ≫ fiberThomPairMap E (TangentSpace I) x := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro v
  change TopPair.Hom.fst (diagonalNormalThomPairIso I M).hom
      (TopPair.Hom.fst (fiberThomPairMap E _ x) v) =
    TopPair.Hom.fst (fiberThomPairMap E (TangentSpace I) x)
      (TopPair.Hom.fst (diagonalNormalFiberPairIso I M x).hom v)
  erw [fiberThomPairMap_fst_apply, diagonalNormalThomPairIso_hom_fst_apply,
    diagonalNormalFiberPairIso_hom_fst_apply, fiberThomPairMap_fst_apply,
    diagonalNormalBundleHomeomorph_apply]

/-- Restriction to an original tangent fibre commutes with the inverse Thom-pair isomorphism. -/
theorem fiberThomPairMap_comp_diagonalNormalThomPairIso_inv (x : M) :
    fiberThomPairMap E (TangentSpace I) x ≫ (diagonalNormalThomPairIso I M).inv =
      (diagonalNormalFiberPairIso I M x).inv ≫
        fiberThomPairMap E (fun x =>
          (diagonalSmoothEmbedding I M (n := 1)).NormalSpace x one_ne_zero) x := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro v
  change TopPair.Hom.fst (diagonalNormalThomPairIso I M).inv
      (TopPair.Hom.fst (fiberThomPairMap E (TangentSpace I) x) v) =
    TopPair.Hom.fst (fiberThomPairMap E _ x)
      (TopPair.Hom.fst (diagonalNormalFiberPairIso I M x).inv v)
  erw [fiberThomPairMap_fst_apply, diagonalNormalThomPairIso_inv_fst_apply,
    diagonalNormalFiberPairIso_inv_fst_apply, fiberThomPairMap_fst_apply,
    diagonalNormalBundleHomeomorph_symm_apply, diagonalNormalSpaceEquiv_symm_apply]

end Pair

section Classes
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (R : Type) [CommRing R]

/-- The actual diagonal normal-pair isomorphism preserves and reflects Thom classes. -/
theorem isThomClass_diagonalNormalThomPairIso_iff
    (u : (thomPair E (TangentSpace I : M → Type)).singularCohomology (ModuleCat.of R R) R
      (ModuleCat.of R R) (Module.finrank ℝ E)) :
    IsThomClass E (fun x =>
        (diagonalSmoothEmbedding I M (n := 1)).NormalSpace x one_ne_zero)
        (TopPair.singularCohomologyMap (diagonalNormalThomPairIso I M).hom _ u) ↔
      IsThomClass E (TangentSpace I : M → Type) u := by
  simp only [isThomClass_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro x
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    fiberThomPairMap_comp_diagonalNormalThomPairIso_hom,
    TopPair.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
  let F := TopPair.singularCohomologyFunctor (ModuleCat.of R R) R (ModuleCat.of R R)
    (Module.finrank ℝ E)
  let e := (F.mapIso (diagonalNormalFiberPairIso I M x).op).toLinearEquiv
  let v : F.obj (Opposite.op (TopPair.ofSubset (X := TopCat.of (TangentSpace I x))
      ({0}ᶜ : Set (TangentSpace I x)))) :=
    TopPair.singularCohomologyMap (fiberThomPairMap E (TangentSpace I) x) _ u
  change Submodule.span R {e v} = ⊤ ↔ Submodule.span R {v} = ⊤
  have hspan := Submodule.span_image_linearEquiv e (s := {v})
  simp only [Set.image_singleton] at hspan
  exact (iff_of_eq (congrArg (· = ⊤) hspan)).trans Submodule.map_eq_top_iff

/-- The diagonal normal-pair isomorphism intertwines the original Euler-class maps in every
degree, before a Thom class is chosen. -/
theorem eulerClass_diagonalNormalThomPairIso (n : ℕ) :
    TopPair.singularCohomologyMap (diagonalNormalThomPairIso I M).hom n ≫
        eulerClass (ModuleCat.of R R) R (ModuleCat.of R R) E
          (fun x => (diagonalSmoothEmbedding I M (n := 1)).NormalSpace x one_ne_zero) n =
      eulerClass (ModuleCat.of R R) R (ModuleCat.of R R) E (TangentSpace I : M → Type) n := by
  have hzero : zeroSectionHom E (fun x =>
        (diagonalSmoothEmbedding I M (n := 1)).NormalSpace x one_ne_zero) ≫
        TopPair.Hom.fst (diagonalNormalThomPairIso I M).hom =
      (𝟙 (TopCat.of M)) ≫ zeroSectionHom E (TangentSpace I) := by
    apply TopCat.ext
    intro x
    change TopPair.Hom.fst (diagonalNormalThomPairIso I M).hom
      (zeroSectionHom E _ x) = zeroSectionHom E (TangentSpace I) x
    erw [zeroSectionHom_apply, zeroSectionHom_apply,
      diagonalNormalThomPairIso_hom_fst_apply, diagonalNormalBundleHomeomorph_zeroSection]
  simpa only [TopCat.singularCohomologyMap_id, Category.comp_id] using
    (eulerClass_naturality (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
      E (TangentSpace I : M → Type) (diagonalNormalThomPairIso I M).hom
        (𝟙 (TopCat.of M)) hzero n)

end Classes
end Smoothability
