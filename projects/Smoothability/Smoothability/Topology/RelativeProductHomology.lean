/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeProduct
public import Smoothability.Topology.RelativeCupEvaluation

/-! # Original relative product homology and field-valued cohomology detection

The relative shuffle is normalized only by the coefficient unitor. Algebraic Künneth gives an
isomorphism over a semisimple ring. The resulting cross products generate the actual homology of
`(X × P.fst, X × P.snd)`; the original relative Kronecker map then detects its cohomology over
a field. No connectedness or finite-dimensionality hypothesis is imposed on the spaces.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex
open scoped TensorProduct
noncomputable section
namespace Smoothability
variable (k : Type) [CommRing k] (X : TopCat.{0}) (P : TopPair.{0})
local notation "Rₖ" => ModuleCat.of k k

/-- The relative singular shuffle with the coefficient tensor unit identified with k. -/
@[expose] def relativeShuffleUnit :
    ((TopCat.toSSet.obj X).chainComplex Rₖ ⊗ P.singularChainComplex Rₖ) ⟶
      (topPairProdLeft X P).singularChainComplex Rₖ :=
  relativeShuffle k X P ≫
    ((SSetPair.chainComplexFunctor (ModuleCat.{0} k)).map (λ_ Rₖ).hom).app
      (TopPair.toSSetPair.obj (topPairProdLeft X P))

/-- Coefficient normalization preserves the relative shuffle quasi-isomorphism. -/
theorem quasiIso_relativeShuffleUnit : QuasiIso (relativeShuffleUnit k X P) := by
  have := quasiIso_relativeShuffle k X P
  unfold relativeShuffleUnit
  infer_instance

/-- The normalized relative shuffle commutes with the original maps of spaces and pairs. -/
theorem relativeShuffleUnit_naturality {Y : TopCat.{0}} {Q : TopPair.{0}}
    (f : X ⟶ Y) (g : P ⟶ Q) :
    (SSet.chainComplexMap (TopCat.toSSet.map f) Rₖ ⊗ₘ
        TopPair.singularChainComplexMap g Rₖ) ≫ relativeShuffleUnit k Y Q =
      relativeShuffleUnit k X P ≫
        TopPair.singularChainComplexMap (topPairProdLeftMap f g) Rₖ := by
  let τ := (SSetPair.chainComplexFunctor (ModuleCat.{0} k)).map (λ_ Rₖ).hom
  have hn := τ.naturality (TopPair.toSSetPair.map (topPairProdLeftMap f g))
  unfold relativeShuffleUnit
  rw [← Category.assoc, relativeShuffle_naturality, Category.assoc]
  exact (congrArg (relativeShuffle k X P ≫ ·) hn).trans (Category.assoc _ _ _).symm

/-- The original relative singular homology cross product with coefficients in k. -/
@[expose] def relativeModuleHomologyCross (p q n : ℕ) (h : p + q = n) :
    singularModuleHomology k p X ⊗[k] relativeModuleHomology k P q →ₗ[k]
      relativeModuleHomology k (topPairProdLeft X P) n :=
  (homologyCross ((TopCat.toSSet.obj X).chainComplex Rₖ) (P.singularChainComplex Rₖ) p q n h ≫
    homologyMap (relativeShuffleUnit k X P) n).hom

/-- Relative homological cross products are natural in both original factors. -/
theorem relativeModuleHomologyCross_naturality {Y : TopCat.{0}} {Q : TopPair.{0}}
    (f : X ⟶ Y) (g : P ⟶ Q) (p q n : ℕ) (h : p + q = n) :
    (((singularHomologyFunctor (ModuleCat.{0} k) p).obj Rₖ).map f ⊗ₘ
        TopPair.singularHomologyMap g Rₖ q) ≫
      ModuleCat.ofHom (relativeModuleHomologyCross k Y Q p q n h) =
    ModuleCat.ofHom (relativeModuleHomologyCross k X P p q n h) ≫
      TopPair.singularHomologyMap (topPairProdLeftMap f g) Rₖ n := by
  change (homologyMap (SSet.chainComplexMap (TopCat.toSSet.map f) Rₖ) p ⊗ₘ
      homologyMap (TopPair.singularChainComplexMap g Rₖ) q) ≫
      (homologyCross _ _ p q n h ≫ homologyMap (relativeShuffleUnit k Y Q) n) =
    (homologyCross _ _ p q n h ≫ homologyMap (relativeShuffleUnit k X P) n) ≫
      homologyMap (TopPair.singularChainComplexMap (topPairProdLeftMap f g) Rₖ) n
  rw [← Category.assoc, homologyCross_naturality, Category.assoc,
    ← homologyMap_comp]
  have hn : HomologicalComplex.tensorHom (SSet.chainComplexMap (TopCat.toSSet.map f) Rₖ)
      (TopPair.singularChainComplexMap g Rₖ) ≫ relativeShuffleUnit k Y Q =
    relativeShuffleUnit k X P ≫
      TopPair.singularChainComplexMap (topPairProdLeftMap f g) Rₖ :=
    relativeShuffleUnit_naturality k X P f g
  rw [hn, homologyMap_comp, Category.assoc]

/-- The direct sum of the original relative homological cross products in a fixed degree. -/
@[expose] def relativeHomologyKunnethUnit (n : ℕ) :
    GradedObject.Monoidal.tensorObj (fun p => singularModuleHomology k p X)
        (fun q => relativeModuleHomology k P q) n ⟶
      relativeModuleHomology k (topPairProdLeft X P) n :=
  homologyKunneth ((TopCat.toSSet.obj X).chainComplex Rₖ) (P.singularChainComplex Rₖ) n ≫
    homologyMap (relativeShuffleUnit k X P) n

/-- Each homogeneous summand of the relative Künneth map is its original cross product. -/
theorem ι_relativeHomologyKunnethUnit (p q n : ℕ) (h : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p => singularModuleHomology k p X)
        (fun q => relativeModuleHomology k P q) p q n h ≫ relativeHomologyKunnethUnit k X P n =
      ModuleCat.ofHom (relativeModuleHomologyCross k X P p q n h) :=
  ι_homologyKunneth_assoc ((TopCat.toSSet.obj X).chainComplex Rₖ)
    (P.singularChainComplex Rₖ) n p q h _

/-- The original relative Künneth map is an isomorphism over a semisimple ring. -/
theorem isIso_relativeHomologyKunnethUnit [IsSemisimpleRing k] (n : ℕ) :
    IsIso (relativeHomologyKunnethUnit k X P n) := by
  have := quasiIso_relativeShuffleUnit k X P
  have : IsIso (homologyKunneth ((TopCat.toSSet.obj X).chainComplex Rₖ)
      (P.singularChainComplex Rₖ) n) := inferInstance
  have : IsIso (homologyMap (relativeShuffleUnit k X P) n) := inferInstance
  exact IsIso.comp_isIso (f := homologyKunneth ((TopCat.toSSet.obj X).chainComplex Rₖ)
    (P.singularChainComplex Rₖ) n) (h := homologyMap (relativeShuffleUnit k X P) n)

/-- Linear maps out of actual relative product homology are detected on cross products. -/
theorem relativeModuleHomology_prod_hom_ext [IsSemisimpleRing k]
    {V : Type} [AddCommGroup V] [Module k V] (n : ℕ)
    (f g : relativeModuleHomology k (topPairProdLeft X P) n →ₗ[k] V)
    (hfg : ∀ (p q : ℕ) (h : p + q = n)
      (a : singularModuleHomology k p X) (b : relativeModuleHomology k P q),
      f (relativeModuleHomologyCross k X P p q n h (a ⊗ₜ[k] b)) =
        g (relativeModuleHomologyCross k X P p q n h (a ⊗ₜ[k] b))) : f = g := by
  have he : ModuleCat.ofHom f = ModuleCat.ofHom g := by
    have := isIso_relativeHomologyKunnethUnit k X P n
    apply (cancel_epi (relativeHomologyKunnethUnit k X P n)).mp
    apply GradedObject.Monoidal.tensorObj_ext
    intro p q h
    change (GradedObject.Monoidal.ιTensorObj _ _ p q n h ≫
        relativeHomologyKunnethUnit k X P n) ≫ _ =
      (GradedObject.Monoidal.ιTensorObj _ _ p q n h ≫ relativeHomologyKunnethUnit k X P n) ≫ _
    rw [ι_relativeHomologyKunnethUnit]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext a b
    exact hfg p q h a b
  exact congrArg ModuleCat.Hom.hom he

/-- If relative homology of the pair vanishes through degree n, so does that of its product. -/
theorem subsingleton_relativeModuleHomology_prod [IsSemisimpleRing k] (n : ℕ)
    (hP : ∀ q ≤ n, Subsingleton (relativeModuleHomology k P q)) :
    Subsingleton (relativeModuleHomology k (topPairProdLeft X P) n) := by
  have hid : (LinearMap.id : relativeModuleHomology k (topPairProdLeft X P) n →ₗ[k]
      relativeModuleHomology k (topPairProdLeft X P) n) = 0 := by
    apply relativeModuleHomology_prod_hom_ext k X P n
    intro p q h a b
    have := hP q (by omega)
    rw [Subsingleton.elim b 0, TensorProduct.tmul_zero, map_zero]
    rfl
  exact ⟨fun a b => (LinearMap.congr_fun hid a).trans (LinearMap.congr_fun hid b).symm⟩

end Smoothability

namespace Smoothability
variable (K : Type) [Field K] (X : TopCat.{0}) (P : TopPair.{0})

/-- Field-valued relative cohomology is the dual of original relative homology. -/
@[expose] def relativeModuleEvaluationEquiv (n : ℕ) :
    P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n ≃ₗ[K]
      (relativeModuleHomology K P n →ₗ[K] K) := by
  let : Injective (ModuleCat.of K K) := moduleCat_injective_field K _
  exact (TauCeti.ChainComplex.kroneckerEquiv K (P.singularChainComplex (ModuleCat.of K K))
    (ModuleCat.of K K) n).trans ModuleCat.homLinearEquiv

/-- The equivalence uses the original relative Kronecker evaluation. -/
@[simp] theorem relativeModuleEvaluationEquiv_apply (n : ℕ)
    (a : P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :
    relativeModuleEvaluationEquiv K P n a = relativeModuleEvaluation K P n a := by
  simp only [relativeModuleEvaluationEquiv, LinearEquiv.trans_apply,
    TauCeti.ChainComplex.kroneckerEquiv_apply]
  change _ = (P.singularKronecker (R := ModuleCat.of K K) (M := ModuleCat.of K K) K n a).hom
  rw [TopPair.singularKronecker_def]
  rfl

/-- Actual cohomology of a product pair is detected on original relative cross products. -/
theorem relativeModuleCohomology_prod_ext (n : ℕ)
    (a b : (topPairProdLeft X P).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hab : ∀ (p q : ℕ) (h : p + q = n)
      (c : singularModuleHomology K p X) (d : relativeModuleHomology K P q),
      relativeModuleEvaluation K (topPairProdLeft X P) n a
        (relativeModuleHomologyCross K X P p q n h (c ⊗ₜ[K] d)) =
      relativeModuleEvaluation K (topPairProdLeft X P) n b
        (relativeModuleHomologyCross K X P p q n h (c ⊗ₜ[K] d))) : a = b := by
  apply (relativeModuleEvaluationEquiv K (topPairProdLeft X P) n).injective
  simp only [relativeModuleEvaluationEquiv_apply]
  exact relativeModuleHomology_prod_hom_ext K X P n _ _ hab

end Smoothability
