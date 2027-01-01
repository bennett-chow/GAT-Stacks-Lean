import IndexTheory.DeRham.SSetImageCupPairing
import IndexTheory.Topology.SingularRelativeFiniteDimension
import IndexTheory.DeRham.SSetRelativeKroneckerMap
import DifferentialGeometry.Topology.Manifold.InteriorAtlas
import DifferentialGeometry.Topology.Homology.CompactHomologyFamily
import DifferentialGeometry.Topology.Manifold.Orientation
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import DifferentialGeometry.Topology.Homology.Relative.Excision
import DifferentialGeometry.Topology.Manifold.Boundary.DefiningCollar
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import IndexTheory.Topology.SingularRelativeHomologyMap
import IndexTheory.DeRham.SSetCohomology
import IndexTheory.DeRham.SSetCupProduct
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CapProduct
import DifferentialGeometry.Topology.Homology.CompactlySupportedCohomology.Manifold
import DifferentialGeometry.Topology.Homology.CompactHomologyLocalGenerators
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeCapToAbsoluteHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainExcision

/-!
# Lefschetz duality radical and the boundary signature form

For a compact oriented smooth manifold with boundary: an integral relative fundamental class in
`H_N(K, ∂K; ℤ)`, unique with prescribed local generators determined by the orientation; the
integral cap map from relative cohomology onto homology is surjective (via compact-support
duality on the interior and the collar); a real class pairing to zero with every integral cycle
vanishes. Consequently the right radical of the real Lefschetz pairing
`H^k(K, ∂K; ℝ) × H^m(K; ℝ) → ℝ` vanishes, and in dimension four the cup pairing on
`range(H²(K, ∂K; ℝ) → H²(K; ℝ))` evaluated on the real image of a fundamental cycle is
finite-dimensional, symmetric and nondegenerate. Not proved here: a characterization of the
real relative fundamental class over `ℝ`, and the left radical.
-/

universe u
open scoped Manifold ContDiff

noncomputable section

open CategoryTheory

namespace IndexTheory.DeRham


/-- The Lefschetz pairing `Hᵖ(P; ℝ) × Hᑫ(P.right; ℝ) → ℝ`, `(x, y) ↦ ⟨x ⌣ y, c⟩`, of a relative
class with an absolute class against a relative homology class `c` in degree `N = p + q`. -/
def ssetLefschetzPairing (P : SSetPair.{u}) (p q N : ℕ) (hN : p + q = N)
    (c : P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) N) :
    ssetRelativeCohomology P p →ₗ[ℝ] ssetCohomology P.right q →ₗ[ℝ] ℝ :=
  (ssetRelativeCohomologyCup P p q N hN).compr₂
    ((LinearMap.applyₗ (R := ℝ) (M₂ := ℝ) c).comp (ssetRelativeKroneckerPairing P N))

@[simp]
theorem ssetLefschetzPairing_apply (P : SSetPair.{u}) (p q N : ℕ) (hN : p + q = N)
    (c : P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) N)
    (x : ssetRelativeCohomology P p) (y : ssetCohomology P.right q) :
    ssetLefschetzPairing P p q N hN c x y =
      ssetRelativeKroneckerPairing P N (ssetRelativeCohomologyCup P p q N hN x y) c := rfl

/-- If no nonzero absolute degree-two class pairs to zero with every relative degree-two class
under the Lefschetz pairing, the descended image pairing in degree two is nondegenerate. -/
theorem ssetImageCupPairing_two_nondegenerate
    (P : SSetPair.{u})
    (c : P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) 4)
    (h : LinearMap.ker (ssetLefschetzPairing P 2 2 4 rfl c).flip = ⊥) :
    (ssetImageCupPairing P 2 c).Nondegenerate := by
  have hj : ∀ x : ssetRelativeCohomology P 2,
      (∀ y, ssetRelativeCupPairing P 2 c y x = 0) →
        ssetRelativeToAbsoluteCohomology P 2 x = 0 := by
    intro x hx
    have hmem : ssetRelativeToAbsoluteCohomology P 2 x ∈
        LinearMap.ker (ssetLefschetzPairing P 2 2 4 rfl c).flip := by
      apply LinearMap.mem_ker.mpr
      ext y
      exact hx y
    rw [h] at hmem
    exact (Submodule.mem_bot ℝ).mp hmem
  have hsymm := ssetRelativeCupPairing_isSymm_two P c
  have hL : (ssetRelativeCupPairing P 2 c).ker =
      (ssetRelativeToAbsoluteCohomology P 2).ker := by
    ext x
    constructor
    · intro hx
      apply LinearMap.mem_ker.mpr
      apply hj x
      intro y
      rw [← hsymm.eq x y]
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
    · intro hx
      apply LinearMap.mem_ker.mpr
      ext y
      simp only [ssetRelativeCupPairing_apply,
        ssetRelativeCohomologyCup_eq_zero_of_toAbsolute_eq_zero_left P 2 2 (2 * 2) (by omega)
          x (LinearMap.mem_ker.mp hx) y, map_zero, LinearMap.zero_apply]
  have hR : (LinearMap.flip (ssetRelativeCupPairing P 2 c)).ker =
      (ssetRelativeToAbsoluteCohomology P 2).ker := by
    ext x
    constructor
    · intro hx
      apply LinearMap.mem_ker.mpr
      apply hj x
      intro y
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
    · intro hx
      apply LinearMap.mem_ker.mpr
      ext y
      change ssetRelativeCupPairing P 2 c y x = 0
      simp only [ssetRelativeCupPairing_apply,
        ssetRelativeCohomologyCup_eq_zero_of_toAbsolute_eq_zero_right P 2 2 (2 * 2) (by omega)
          y x (LinearMap.mem_ker.mp hx), map_zero, LinearMap.zero_apply]
  exact LinearMap.BilinForm.descendRange_nondegenerate _ _ hL hR

end IndexTheory.DeRham

namespace IndexTheory.DeRham

open DifferentialGeometry.Topology.SingularPair in
/-- For a compact smooth four-manifold `M` with boundary and a relative class `c` in degree four,
if the Lefschetz pairing against `c` has zero right radical, then the descended image pairing on
`range (H²(M, ∂M; ℝ) → H²(M; ℝ))` is a symmetric nondegenerate form on a finite-dimensional
space, so its signature is defined. -/
theorem boundaryImageCupPairing_two_finiteDimensional_isSymm_nondegenerate
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [CompactSpace M]
    (c : (pair (TopCat.of M) ((𝓡∂ 4).boundary M)).homology
      (C := ModuleCat.{0} ℝ) (ModuleCat.of ℝ (ULift.{0} ℝ)) 4)
    (h : LinearMap.ker (ssetLefschetzPairing (pair (TopCat.of M) ((𝓡∂ 4).boundary M))
      2 2 4 rfl c).flip = ⊥) :
    FiniteDimensional ℝ
        (ssetRelativeToAbsoluteCohomology (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2).range ∧
      (ssetImageCupPairing (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2 c).IsSymm ∧
      (ssetImageCupPairing (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2 c).Nondegenerate :=
  ⟨DifferentialGeometry.Homology.finiteDimensional_singularRelativeCohomologyImage_boundary
      (n := 4) (M := M) 2,
    ssetImageCupPairing_isSymm_two _ c, ssetImageCupPairing_two_nondegenerate _ c h⟩

end IndexTheory.DeRham

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace IndexTheory.DeRham


/-- Forgetting real scalars to integer scalars. -/
abbrev realToIntModule : ModuleCat.{u} ℝ ⥤ ModuleCat.{u} ℤ :=
  ModuleCat.restrictScalars.{u} (algebraMap ℤ ℝ)

variable (R : ModuleCat.{u} ℝ)

/-- Forgetting real scalars degreewise on chain complexes. -/
abbrev realToIntChain : ChainComplex (ModuleCat.{u} ℝ) ℕ ⥤ ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  realToIntModule.{u}.mapHomologicalComplex (ComplexShape.down ℕ)

/-- Simplicial chains with real coefficients, restricted to integers, are the simplicial chains
with the restricted coefficient module. -/
def ssetChainRestrictIso (X : SSet.{u}) :
    realToIntChain.obj (X.chainComplex R) ≅ X.chainComplex (realToIntModule.obj R) :=
  (SSet.chainComplexFunctorObjCompMapIso realToIntModule R).app X

@[reassoc]
theorem ssetChainRestrictIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    realToIntChain.map (SSet.chainComplexMap f R) ≫ (ssetChainRestrictIso R Y).hom =
      (ssetChainRestrictIso R X).hom ≫ SSet.chainComplexMap f (realToIntModule.obj R) :=
  (SSet.chainComplexFunctorObjCompMapIso realToIntModule R).hom.naturality f

private theorem chainComplexπ_naturality {C : Type*} [Category* C] [HasCoproducts.{u} C]
    [Preadditive C] (A : C) {P Q : SSetPair.{u}} (φ : P ⟶ Q) :
    SSet.chainComplexMap φ.hom.right A ≫ Q.chainComplexπ A =
      P.chainComplexπ A ≫ SSetPair.chainComplexMap φ A :=
  ((SSetPair.chainComplexFunctorπ C).app A).naturality φ

variable (P : SSetPair.{u})

private def mappedCokernelIsColimit :
    IsColimit ((P.cokernelCoforkChainComplex R).map realToIntChain) :=
  CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkChainComplex R) realToIntChain

private theorem restrict_hom_condition :
    realToIntChain.map (SSet.chainComplexMap P.hom R) ≫
        ((ssetChainRestrictIso R P.right).hom ≫ P.chainComplexπ (realToIntModule.obj R)) = 0 := by
  have h := ssetChainRestrictIso_naturality R P.hom
  rw [← Category.assoc]
  erw [h]
  rw [Category.assoc]
  erw [P.chainComplex_condition (realToIntModule.obj R)]
  exact Limits.comp_zero

private theorem restrict_inv_condition :
    SSet.chainComplexMap P.hom (realToIntModule.obj R) ≫
        ((ssetChainRestrictIso R P.right).inv ≫ realToIntChain.map (P.chainComplexπ R)) = 0 := by
  have h0 := ssetChainRestrictIso_naturality R P.hom
  have h : SSet.chainComplexMap P.hom (realToIntModule.obj R) ≫
      (ssetChainRestrictIso R P.right).inv =
      (ssetChainRestrictIso R P.left).inv ≫
        realToIntChain.map (SSet.chainComplexMap P.hom R) := by
    rw [Iso.comp_inv_eq, Category.assoc]
    erw [h0]
    exact (Iso.inv_hom_id_assoc _ _).symm
  rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp]
  erw [P.chainComplex_condition R]
  rw [Functor.map_zero, Limits.comp_zero]

private def restrictHom :
    realToIntChain.obj (P.chainComplex R) ⟶ P.chainComplex (realToIntModule.obj R) :=
  Cofork.IsColimit.desc (mappedCokernelIsColimit R P)
    ((ssetChainRestrictIso R P.right).hom ≫ P.chainComplexπ (realToIntModule.obj R))
    (by rw [restrict_hom_condition]; exact (Limits.zero_comp).symm)

private def restrictInv :
    P.chainComplex (realToIntModule.obj R) ⟶ realToIntChain.obj (P.chainComplex R) :=
  Cofork.IsColimit.desc (P.isColimitCokernelCoforkChainComplex (realToIntModule.obj R))
    ((ssetChainRestrictIso R P.right).inv ≫ realToIntChain.map (P.chainComplexπ R))
    (by rw [restrict_inv_condition]; exact (Limits.zero_comp).symm)

private theorem π_restrictHom :
    realToIntChain.map (P.chainComplexπ R) ≫ restrictHom R P =
      (ssetChainRestrictIso R P.right).hom ≫ P.chainComplexπ (realToIntModule.obj R) :=
  Cofork.IsColimit.π_desc (mappedCokernelIsColimit R P)

private theorem π_restrictInv :
    P.chainComplexπ (realToIntModule.obj R) ≫ restrictInv R P =
      (ssetChainRestrictIso R P.right).inv ≫ realToIntChain.map (P.chainComplexπ R) :=
  Cofork.IsColimit.π_desc (P.isColimitCokernelCoforkChainComplex (realToIntModule.obj R))

/-- Relative simplicial chains with real coefficients, restricted to integers, are the relative
simplicial chains with the restricted coefficient module. -/
def ssetPairChainRestrictIso :
    realToIntChain.obj (P.chainComplex R) ≅ P.chainComplex (realToIntModule.obj R) where
  hom := restrictHom R P
  inv := restrictInv R P
  hom_inv_id := by
    apply Cofork.IsColimit.hom_ext (mappedCokernelIsColimit R P)
    change realToIntChain.map (P.chainComplexπ R) ≫ _ =
      realToIntChain.map (P.chainComplexπ R) ≫ 𝟙 _
    rw [← Category.assoc, π_restrictHom, Category.assoc, π_restrictInv, Iso.hom_inv_id_assoc,
      Category.comp_id]
  inv_hom_id := by
    apply Cofork.IsColimit.hom_ext
      (P.isColimitCokernelCoforkChainComplex (realToIntModule.obj R))
    change P.chainComplexπ (realToIntModule.obj R) ≫ _ =
      P.chainComplexπ (realToIntModule.obj R) ≫ 𝟙 _
    rw [← Category.assoc, π_restrictInv, Category.assoc, π_restrictHom, Iso.inv_hom_id_assoc,
      Category.comp_id]

@[reassoc]
theorem map_chainComplexπ_ssetPairChainRestrictIso_hom :
    realToIntChain.map (P.chainComplexπ R) ≫ (ssetPairChainRestrictIso R P).hom =
      (ssetChainRestrictIso R P.right).hom ≫ P.chainComplexπ (realToIntModule.obj R) :=
  π_restrictHom R P

variable {P}

@[reassoc]
theorem ssetPairChainRestrictIso_naturality {Q : SSetPair.{u}} (φ : P ⟶ Q) :
    realToIntChain.map (SSetPair.chainComplexMap φ R) ≫ (ssetPairChainRestrictIso R Q).hom =
      (ssetPairChainRestrictIso R P).hom ≫
        SSetPair.chainComplexMap φ (realToIntModule.obj R) := by
  apply Cofork.IsColimit.hom_ext (mappedCokernelIsColimit R P)
  change realToIntChain.map (P.chainComplexπ R) ≫ _ = realToIntChain.map (P.chainComplexπ R) ≫ _
  rw [← Category.assoc, ← Functor.map_comp, ← chainComplexπ_naturality, Functor.map_comp,
    Category.assoc, map_chainComplexπ_ssetPairChainRestrictIso_hom,
    ssetChainRestrictIso_naturality_assoc, chainComplexπ_naturality,
    map_chainComplexπ_ssetPairChainRestrictIso_hom_assoc]

variable (P) in
/-- Real relative homology, restricted to integers, is relative homology with the restricted
coefficient module. -/
def ssetPairHomologyRestrictIso (n : ℕ) :
    realToIntModule.obj (P.homology R n) ≅ P.homology (realToIntModule.obj R) n :=
  (((P.chainComplex R).sc n).mapHomologyIso realToIntModule).symm ≪≫
    HomologicalComplex.homologyMapIso (ssetPairChainRestrictIso R P) n

theorem ssetPairHomologyRestrictIso_naturality {Q : SSetPair.{u}} (φ : P ⟶ Q) (n : ℕ) :
    realToIntModule.map (SSetPair.homologyMap φ R n) ≫ (ssetPairHomologyRestrictIso R Q n).hom =
      (ssetPairHomologyRestrictIso R P n).hom ≫
        SSetPair.homologyMap φ (realToIntModule.obj R) n := by
  have h1 : realToIntModule.map (SSetPair.homologyMap φ R n) ≫
      (((Q.chainComplex R).sc n).mapHomologyIso realToIntModule).inv =
      (((P.chainComplex R).sc n).mapHomologyIso realToIntModule).inv ≫
        HomologicalComplex.homologyMap (realToIntChain.map (SSetPair.chainComplexMap φ R)) n :=
    ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor _ _ n).map (SSetPair.chainComplexMap φ R))
      realToIntModule
  have h2 := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (ssetPairChainRestrictIso_naturality R φ)
  simp only [HomologicalComplex.homologyMap_comp] at h2
  change realToIntModule.map (SSetPair.homologyMap φ R n) ≫
      ((((Q.chainComplex R).sc n).mapHomologyIso realToIntModule).inv ≫
        HomologicalComplex.homologyMap (ssetPairChainRestrictIso R Q).hom n) =
    ((((P.chainComplex R).sc n).mapHomologyIso realToIntModule).inv ≫
        HomologicalComplex.homologyMap (ssetPairChainRestrictIso R P).hom n) ≫
      HomologicalComplex.homologyMap (SSetPair.chainComplexMap φ (realToIntModule.obj R)) n
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ HomologicalComplex.homologyMap (ssetPairChainRestrictIso R Q).hom n) h1).trans
      ((Category.assoc _ _ _).trans
        ((congrArg ((((P.chainComplex R).sc n).mapHomologyIso realToIntModule).inv ≫ ·) h2).trans
          (Category.assoc _ _ _).symm)))

/-- A map of simplicial pairs is bijective on real relative homology once it is an isomorphism on
relative homology with the coefficient module restricted to the integers. -/
theorem bijective_ssetPairHomologyMap_of_isIso_restrict {Q : SSetPair.{u}} (φ : P ⟶ Q) (n : ℕ)
    (h : IsIso (SSetPair.homologyMap φ (realToIntModule.obj R) n)) :
    Function.Bijective (SSetPair.homologyMap φ R n) := by
  have heq : realToIntModule.map (SSetPair.homologyMap φ R n) =
      (ssetPairHomologyRestrictIso R P n).hom ≫
        SSetPair.homologyMap φ (realToIntModule.obj R) n ≫
          (ssetPairHomologyRestrictIso R Q n).inv := by
    rw [← Category.assoc, ← ssetPairHomologyRestrictIso_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hiso : IsIso (realToIntModule.map (SSetPair.homologyMap φ R n)) := by
    rw [heq]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso (realToIntModule.map (SSetPair.homologyMap φ R n))

/-- A map of simplicial pairs that is bijective on real relative homology is bijective on real
relative cohomology. -/
theorem bijective_ssetRelativeCohomologyPullback_of_bijective {Q : SSetPair.{u}} (φ : P ⟶ Q)
    (k : ℕ)
    (h : Function.Bijective (SSetPair.homologyMap φ (ModuleCat.of ℝ (ULift.{u} ℝ)) k)) :
    Function.Bijective (ssetRelativeCohomologyPullback φ k) := by
  let e := LinearEquiv.ofBijective (SSetPair.homologyMap φ (ModuleCat.of ℝ (ULift.{u} ℝ)) k).hom h
  have hcomp : ⇑(ssetRelativeKroneckerPairing P k) ∘ ⇑(ssetRelativeCohomologyPullback φ k) =
      ⇑e.dualMap ∘ ⇑(ssetRelativeKroneckerPairing Q k) := by
    funext α
    apply LinearMap.ext
    intro z
    exact ssetRelativeKroneckerPairing_pullback φ k α z
  have hP : Function.Bijective (ssetRelativeKroneckerPairing P k) :=
    ⟨ssetRelativeKroneckerPairing_injective P k, ssetRelativeKroneckerPairing_surjective P k⟩
  have hQ : Function.Bijective (ssetRelativeKroneckerPairing Q k) :=
    ⟨ssetRelativeKroneckerPairing_injective Q k, ssetRelativeKroneckerPairing_surjective Q k⟩
  apply (hP.of_comp_iff' _).mp
  rw [hcomp]
  exact e.dualMap.bijective.comp hQ

/-- A map of simplicial pairs inducing isomorphisms on relative homology with real coefficients
restricted to the integers is bijective on real relative cohomology. -/
theorem bijective_ssetRelativeCohomologyPullback_of_isIso_restrict {Q : SSetPair.{u}}
    (φ : P ⟶ Q) (k : ℕ)
    (h : IsIso (SSetPair.homologyMap φ (realToIntModule.obj (ModuleCat.of ℝ (ULift.{u} ℝ))) k)) :
    Function.Bijective (ssetRelativeCohomologyPullback φ k) :=
  bijective_ssetRelativeCohomologyPullback_of_bijective φ k
    (bijective_ssetPairHomologyMap_of_isIso_restrict _ φ k h)

end IndexTheory.DeRham

noncomputable section

open Set Function Manifold Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open AlgebraicTopology
open scoped ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Homology

namespace IndexTheory.DeRham


variable {P : SSetPair.{u}}

section Transfer

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k) {X Y : TopCat.{u}} {A : Set X} {B : Set Y}

/-- Bijectivity of a map on relative homology does not depend on the chain model. -/
theorem bijective_pairHomologyMap_of_bijective (f : X ⟶ Y) (hf : Set.MapsTo f A B) (m : ℕ)
    (h : Function.Bijective (relativeHomologyMap R f hf m)) :
    Function.Bijective
      (SSetPair.homologyMap (DifferentialGeometry.Topology.SingularPair.pairMap f hf) R m) := by
  have h1 : SSetPair.homologyMap (DifferentialGeometry.Topology.SingularPair.pairMap f hf) R m =
      (relativeHomologySingularPairIso X A R m).inv ≫ relativeHomologyMap R f hf m ≫
        (relativeHomologySingularPairIso Y B R m).hom := by
    rw [relativeHomologySingularPairIso_hom_natural, Iso.inv_hom_id_assoc]
  rw [h1]
  exact (ConcreteCategory.bijective_of_isIso (relativeHomologySingularPairIso Y B R m).hom).comp
    (h.comp (ConcreteCategory.bijective_of_isIso (relativeHomologySingularPairIso X A R m).inv))

end Transfer
end IndexTheory.DeRham

namespace IndexTheory.Topology


/-- A compact smooth manifold with boundary has a defining function `r` for its boundary and a
closed topological collar `c : ∂M × [0, a] → M` with `r ∘ c` the collar coordinate and
`range c = {r ≤ a}`. This is the topological part of the pinned
`DifferentialGeometry.Manifold.Boundary.exists_definingFunction_sublevel_collar`. -/
theorem exists_definingFunction_boundary_collar
    {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] :
    ∃ r : C(M, ℝ), (∀ x, 0 ≤ r x) ∧ (∀ x, r x = 0 ↔ (𝓡∂ (n + 1)).IsBoundaryPoint x) ∧
      ∃ (a : ℝ) (ha : 0 < a),
        ∃ c : C(BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a, M),
          IsClosedEmbedding c ∧
          (∀ p, c (p, ⟨0, ⟨le_rfl, ha.le⟩⟩) = p.val) ∧
          (∀ q, r (c q) = q.2.val) ∧ range c = {x | r x ≤ a} := by
  obtain ⟨r, _, hrn, hrzero, a, ha, c, hc, _, hc0, hcr, hrange, _⟩ :=
    DifferentialGeometry.Manifold.Boundary.exists_definingFunction_sublevel_collar (n := n) (M := M)
  exact ⟨r, hrn, hrzero, a, ha, c, hc, hc0, hcr, hrange⟩

section Deformation

variable {X : Type*} [TopologicalSpace X]

/-- A deformation of `B` into `A` that fixes `A` makes the inclusion `A ⊆ B` a homotopy
equivalence. -/
theorem exists_homotopyEquiv_inclusion_of_deformation {A B : Set X} (hAB : A ⊆ B)
    (H : unitInterval × X → X) (hc : ContinuousOn H (univ ×ˢ B)) (h0 : ∀ x ∈ B, H (0, x) = x)
    (h1 : ∀ x ∈ B, H (1, x) ∈ A) (hB : ∀ t, ∀ x ∈ B, H (t, x) ∈ B)
    (hA : ∀ t, ∀ x ∈ A, H (t, x) = x) :
    ∃ e : ContinuousMap.HomotopyEquiv A B, ∀ x : A, (e x : X) = x := by
  have hcont : Continuous fun p : unitInterval × B => H (p.1, (p.2 : X)) :=
    hc.comp_continuous (by fun_prop) fun p => ⟨mem_univ _, p.2.2⟩
  let r : C(B, A) :=
    ⟨fun x => ⟨H (1, x), h1 x x.2⟩,
      (hcont.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let i : C(A, B) := ⟨fun a => ⟨a, hAB a.2⟩, by fun_prop⟩
  refine ⟨⟨i, r, ?_, ?_⟩, fun _ => rfl⟩
  · have : r.comp i = ContinuousMap.id A := by
      ext a
      exact hA 1 a a.2
    rw [this]
  · refine ContinuousMap.Homotopic.symm ⟨?_⟩
    exact
      { toFun := fun p => ⟨H (p.1, p.2), hB p.1 p.2 p.2.2⟩
        continuous_toFun := hcont.subtype_mk _
        map_zero_left := fun x => Subtype.ext (h0 x x.2)
        map_one_left := fun _ => rfl }

end Deformation

section Collar

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (r : C(X, ℝ)) {a : ℝ}
  (c : C(Y × Icc (0 : ℝ) a, X)) (hc : IsEmbedding c)

private theorem collar_scale_mem (t : unitInterval) (q : Icc (0 : ℝ) a) :
    (1 - t.val) * q.val ∈ Icc (0 : ℝ) a := by
  have ht0 := t.property.1
  have ht1 := t.property.2
  have hq0 := q.property.1
  have hqa := q.property.2
  constructor
  · nlinarith
  · nlinarith

open Classical in
/-- Contract the collar coordinate by the factor `1 - t`; points outside the collar are fixed. -/
private def collarDeform (p : unitInterval × X) : X :=
  if hx : p.2 ∈ range c then
    c ((hc.toHomeomorph.symm ⟨p.2, hx⟩).1,
      ⟨(1 - p.1.val) * (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val,
        collar_scale_mem p.1 (hc.toHomeomorph.symm ⟨p.2, hx⟩).2⟩)
  else p.2

private theorem collar_apply_symm (x : X) (hx : x ∈ range c) :
    c (hc.toHomeomorph.symm ⟨x, hx⟩) = x := by
  have h := congrArg Subtype.val (hc.toHomeomorph.apply_symm_apply ⟨x, hx⟩)
  exact h

variable (hr : ∀ q, r (c q) = q.2.val)
include hr

private theorem collar_symm_height (x : X) (hx : x ∈ range c) :
    (hc.toHomeomorph.symm ⟨x, hx⟩).2.val = r x := by
  rw [← hr, collar_apply_symm c hc x hx]

private theorem collarDeform_height (p : unitInterval × X) (hx : p.2 ∈ range c) :
    r (collarDeform c hc p) = (1 - p.1.val) * r p.2 := by
  simp only [collarDeform, dite_eq_left hx]
  rw [hr]
  change (1 - p.1.val) * (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val = _
  rw [collar_symm_height r c hc hr p.2 hx]

private theorem collarDeform_eq_of_height (p : unitInterval × X) (hx : p.2 ∈ range c)
    (hh : (1 - p.1.val) * r p.2 = r p.2) : collarDeform c hc p = p.2 := by
  simp only [collarDeform, dite_eq_left hx]
  have hq : ((hc.toHomeomorph.symm ⟨p.2, hx⟩).1,
      (⟨(1 - p.1.val) * (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val,
        collar_scale_mem p.1 (hc.toHomeomorph.symm ⟨p.2, hx⟩).2⟩ : Icc (0 : ℝ) a)) =
      hc.toHomeomorph.symm ⟨p.2, hx⟩ := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change (1 - p.1.val) * (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val =
      (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val
    rw [collar_symm_height r c hc hr p.2 hx]
    exact hh
  rw [hq, collar_apply_symm c hc p.2 hx]

omit hr in
private theorem continuousOn_collarDeform :
    ContinuousOn (collarDeform c hc) (univ ×ˢ range c) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (univ ×ˢ range c).domRestrict (collarDeform c hc) =
      fun p => c ((hc.toHomeomorph.symm ⟨p.val.2, p.property.2⟩).1,
        ⟨(1 - p.val.1.val) * (hc.toHomeomorph.symm ⟨p.val.2, p.property.2⟩).2.val,
          collar_scale_mem p.val.1 (hc.toHomeomorph.symm ⟨p.val.2, p.property.2⟩).2⟩) := by
    funext p
    simp only [domRestrict_apply, collarDeform, dite_eq_left p.property.2]
  rw [heq]
  have hw : Continuous fun p : (univ ×ˢ range c : Set (unitInterval × X)) =>
      hc.toHomeomorph.symm ⟨p.val.2, p.property.2⟩ :=
    hc.toHomeomorph.symm.continuous.comp
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  refine c.continuous.comp ((continuous_fst.comp hw).prodMk (Continuous.subtype_mk ?_ _))
  exact (continuous_const.sub (continuous_subtype_val.comp
    (continuous_fst.comp continuous_subtype_val))).mul
    (continuous_subtype_val.comp (continuous_snd.comp hw))

include hc in
/-- A collar with height function `r` deformation retracts every sublevel set `{r < b}`,
`b ≤ a`, onto the zero level set `A = {r = 0}`. -/
theorem exists_homotopyEquiv_zero_level_sublevel (hrange : range c = {x | r x ≤ a})
    (hn : ∀ x, 0 ≤ r x) {A : Set X} (hA : ∀ x, x ∈ A ↔ r x = 0) {b : ℝ} (hb : 0 < b)
    (hba : b ≤ a) :
    ∃ e : ContinuousMap.HomotopyEquiv A {x | r x < b}, ∀ x : A, (e x : X) = x := by
  have hsub : {x | r x < b} ⊆ range c := by
    intro x hx
    rw [hrange]
    exact le_trans (le_of_lt hx) hba
  have hAB : A ⊆ {x | r x < b} := by
    intro x hx
    change r x < b
    rw [(hA x).mp hx]
    exact hb
  refine exists_homotopyEquiv_inclusion_of_deformation hAB (collarDeform c hc)
    ((continuousOn_collarDeform c hc).mono (prod_mono subset_rfl hsub)) ?_ ?_ ?_ ?_
  · intro x hx
    apply collarDeform_eq_of_height r c hc hr (0, x) (hsub hx)
    simp
  · intro x hx
    apply (hA _).mpr
    rw [collarDeform_height r c hc hr (1, x) (hsub hx)]
    simp
  · intro t x hx
    change r (collarDeform c hc (t, x)) < b
    rw [collarDeform_height r c hc hr (t, x) (hsub hx)]
    have hx' : r x < b := hx
    have ht0 := t.property.1
    have ht1 := t.property.2
    nlinarith [hn x]
  · intro t x hx
    have hx0 : r x = 0 := (hA x).mp hx
    apply collarDeform_eq_of_height r c hc hr (t, x) (hsub (hAB hx))
    change (1 - t.val) * r x = r x
    rw [hx0, mul_zero]

end Collar

section Homology

variable {k : Type} [Ring k] (R : ModuleCat.{0} k)

/-- A homotopy equivalence induces a chain homotopy equivalence of singular chains. -/
private def singularChainHomotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    HomotopyEquiv (((singularChainComplexFunctor (ModuleCat.{0} k)).obj R).obj (TopCat.of X))
      (((singularChainComplexFunctor (ModuleCat.{0} k)).obj R).obj (TopCat.of Y)) where
  hom := ((singularChainComplexFunctor (ModuleCat.{0} k)).obj R).map (TopCat.ofHom e.toFun)
  inv := ((singularChainComplexFunctor (ModuleCat.{0} k)).obj R).map (TopCat.ofHom e.invFun)
  homotopyHomInvId := by
    rw [← Functor.map_comp]
    exact (TopCat.Homotopy.singularChainComplexFunctorObjMap (X := TopCat.of X)
      (Y := TopCat.of X) (f := TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (g := 𝟙 _)
      (Classical.choice e.left_inv) R).trans (Homotopy.ofEq (by simp))
  homotopyInvHomId := by
    rw [← Functor.map_comp]
    exact (TopCat.Homotopy.singularChainComplexFunctorObjMap (X := TopCat.of Y)
      (Y := TopCat.of Y) (f := TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (g := 𝟙 _)
      (Classical.choice e.right_inv) R).trans (Homotopy.ofEq (by simp))

/-- Relative homology is unchanged when the subspace is enlarged by a homotopy-equivalence
inclusion. -/
theorem bijective_relativeHomologyMap_id_of_homotopyEquiv {X : Type} [TopologicalSpace X]
    {A B : Set X} (hAB : A ⊆ B) (e : ContinuousMap.HomotopyEquiv A B)
    (he : ∀ x : A, (e x : X) = x) (n : ℕ) :
    Function.Bijective (relativeHomologyMap R (𝟙 (TopCat.of X))
      (show Set.MapsTo (𝟙 (TopCat.of X)) A B from fun _ hx => hAB hx) n) := by
  have hsub : relativeSubspaceMap (𝟙 (TopCat.of X))
      (show Set.MapsTo (𝟙 (TopCat.of X)) A B from fun _ hx => hAB hx) =
      TopCat.ofHom e.toFun := by
    ext x
    exact (he x).symm
  have h₁ : QuasiIso (((singularChainComplexFunctor (ModuleCat.{0} k)).obj R).map
      (relativeSubspaceMap (𝟙 (TopCat.of X))
        (show Set.MapsTo (𝟙 (TopCat.of X)) A B from fun _ hx => hAB hx))) := by
    rw [hsub]
    exact (singularChainHomotopyEquiv R e).quasiIso_hom
  have h₂ : QuasiIso (((singularChainComplexFunctor (ModuleCat.{0} k)).obj R).map
      (𝟙 (TopCat.of X))) := by
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  have h₃ : QuasiIso (relativeChainMap R (𝟙 (TopCat.of X))
      (show Set.MapsTo (𝟙 (TopCat.of X)) A B from fun _ hx => hAB hx)) :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃
      (relativeShortComplexMap R (𝟙 (TopCat.of X))
        (show Set.MapsTo (𝟙 (TopCat.of X)) A B from fun _ hx => hAB hx))
      (relativeShortExact (TopCat.of X) A R) (relativeShortExact (TopCat.of X) B R) h₁ h₂
  exact ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap (relativeChainMap R (𝟙 (TopCat.of X))
      (show Set.MapsTo (𝟙 (TopCat.of X)) A B from fun _ hx => hAB hx)) n)

/-- Excision of the complement of an open set `s`, for an open cover `s ∪ t`. -/
theorem bijective_relativeHomologyMap_subtype_of_openCover {X : Type} [TopologicalSpace X]
    {s t : Set X} (hs : IsOpen s) (ht : IsOpen t) (hcover : s ∪ t = univ) (n : ℕ) :
    Function.Bijective (relativeHomologyMap R
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))
      (show Set.MapsTo Subtype.val {x : s | (x : X) ∈ t} t from fun _ hx => hx) n) := by
  rw [← relativeExcisionIso_hom (TopCat.of X) s t R hs ht hcover n]
  exact ConcreteCategory.bijective_of_isIso _

end Homology


section Manifold

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]

/-- Collar lemma for the boundary pair of a compact manifold with boundary. There is a defining
function `r` of the boundary and `a > 0` such that, for `0 < b ≤ a` and every coefficient module,
enlarging the boundary to the collar `{r < b}` does not change relative homology, and excising
the boundary (restricting to the interior `{0 < r}`) does not change it either. -/
theorem exists_definingFunction_boundary_relativeHomology :
    ∃ r : C(M, ℝ), (∀ x, 0 ≤ r x) ∧ (∀ x, r x = 0 ↔ x ∈ (𝓡∂ (n + 1)).boundary M) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ b : ℝ, 0 < b → b ≤ a →
        ∀ (hb : Set.MapsTo (𝟙 (TopCat.of M)) ((𝓡∂ (n + 1)).boundary M) {x | r x < b})
          {k : Type} [Ring k] (R : ModuleCat.{0} k) (m : ℕ),
          Function.Bijective (relativeHomologyMap R (𝟙 (TopCat.of M)) hb m) ∧
          Function.Bijective (relativeHomologyMap R
            (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C({x | 0 < r x}, M)))
            (show Set.MapsTo Subtype.val {x : {x | 0 < r x} | (x : M) ∈ {x | r x < b}}
              {x | r x < b} from fun _ hx => hx) m) := by
  obtain ⟨r, hrn, hrzero, a, ha, c, hc, _, hcr, hrange⟩ :=
    exists_definingFunction_boundary_collar (n := n) (M := M)
  have hA : ∀ x, x ∈ (𝓡∂ (n + 1)).boundary M ↔ r x = 0 := fun x => (hrzero x).symm
  refine ⟨r, hrn, hrzero, a, ha, fun b hb hba hmaps k _ R m => ⟨?_, ?_⟩⟩
  · obtain ⟨e, he⟩ := exists_homotopyEquiv_zero_level_sublevel r c hc.isEmbedding hcr hrange
      hrn hA hb hba
    exact bijective_relativeHomologyMap_id_of_homotopyEquiv R (fun _ hx => hmaps hx) e he m
  · refine bijective_relativeHomologyMap_subtype_of_openCover R
      (isOpen_lt continuous_const r.continuous) (isOpen_lt r.continuous continuous_const) ?_ m
    apply eq_univ_of_forall
    intro x
    rcases (hrn x).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr (by change r x < b; rw [← h]; exact hb)

end Manifold
end IndexTheory.Topology

namespace IndexTheory.DeRham

section ManifoldCohomology

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]

/-- Collar lemma in real relative cohomology of singular simplicial pairs. -/
theorem exists_definingFunction_boundary_relativeCohomology :
    ∃ r : C(M, ℝ), (∀ x, 0 ≤ r x) ∧ (∀ x, r x = 0 ↔ x ∈ (𝓡∂ (n + 1)).boundary M) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ b : ℝ, 0 < b → b ≤ a →
        ∀ (hb : Set.MapsTo (𝟙 (TopCat.of M)) ((𝓡∂ (n + 1)).boundary M) {x | r x < b})
          (m : ℕ),
          Function.Bijective (ssetRelativeCohomologyPullback
            (DifferentialGeometry.Topology.SingularPair.pairMap (𝟙 (TopCat.of M)) hb) m) ∧
          Function.Bijective (ssetRelativeCohomologyPullback
            (DifferentialGeometry.Topology.SingularPair.pairMap
              (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C({x | 0 < r x}, M)))
              (show Set.MapsTo Subtype.val {x : {x | 0 < r x} | (x : M) ∈ {x | r x < b}}
                {x | r x < b} from fun _ hx => hx)) m) := by
  obtain ⟨r, hrn, hrzero, a, ha, h⟩ :=
    IndexTheory.Topology.exists_definingFunction_boundary_relativeHomology (n := n) (M := M)
  refine ⟨r, hrn, hrzero, a, ha, fun b hb hba hmaps m => ⟨?_, ?_⟩⟩
  · exact bijective_ssetRelativeCohomologyPullback_of_bijective _ m
      (bijective_pairHomologyMap_of_bijective _ _ _ m
        (h b hb hba hmaps (ModuleCat.of ℝ (ULift.{0} ℝ)) m).1)
  · exact bijective_ssetRelativeCohomologyPullback_of_bijective _ m
      (bijective_pairHomologyMap_of_bijective _ _ _ m
        (h b hb hba hmaps (ModuleCat.of ℝ (ULift.{0} ℝ)) m).2)

end ManifoldCohomology
end IndexTheory.DeRham

noncomputable section

open CategoryTheory
open scoped Simplicial

namespace IndexTheory.DeRham


variable {X : SSet.{u}}

/-- Apply an additive map of the reals to every coefficient of a real simplicial chain. -/
def ssetChainCoeffMap (g : ℝ →+ ℝ) (k : ℕ) : (ssetChains X).X k →+ (ssetChains X).X k :=
  (ssetChainRepr X k).symm.toLinearMap.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom g).comp (ssetChainRepr X k).toLinearMap.toAddMonoidHom)

theorem ssetChainRepr_ssetChainCoeffMap (g : ℝ →+ ℝ) (k : ℕ) (c : (ssetChains X).X k)
    (σ : X _⦋k⦌) :
    ssetChainRepr X k (ssetChainCoeffMap g k c) σ = g (ssetChainRepr X k c σ) := by
  simp [ssetChainCoeffMap]

private theorem ssetChainCoeffMap_ι (g : ℝ →+ ℝ) {k : ℕ} (σ : X _⦋k⦌) (a : ℝ) :
    ssetChainCoeffMap g k (X.ιChainComplex (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ (ULift.up a)) =
      X.ιChainComplex (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ (ULift.up (g a)) := by
  rw [← ssetChainRepr_symm_single, ← ssetChainRepr_symm_single]
  simp [ssetChainCoeffMap]

/-- Changing coefficients by an additive map commutes with the simplicial boundary. -/
theorem ssetChains_d_ssetChainCoeffMap (g : ℝ →+ ℝ) (k : ℕ) (c : (ssetChains X).X (k + 1)) :
    (ssetChains X).d (k + 1) k (ssetChainCoeffMap g (k + 1) c) =
      ssetChainCoeffMap g k ((ssetChains X).d (k + 1) k c) := by
  obtain ⟨p, rfl⟩ := (ssetChainRepr X (k + 1)).symm.surjective c
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single σ a =>
    rw [ssetChainRepr_symm_single, ssetChainCoeffMap_ι, ssetChains_d_ι, ssetChains_d_ι,
      map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, ssetChainCoeffMap_ι]

/-- Coefficient change preserves cycles. -/
theorem ssetChainCoeffMap_mem_ssetCycles (g : ℝ →+ ℝ) {k : ℕ} {z : (ssetChains X).X k}
    (hz : z ∈ ssetCycles X k) : ssetChainCoeffMap g k z ∈ ssetCycles X k := by
  cases k with
  | zero => simp [ssetCycles_zero]
  | succ k =>
    rw [mem_ssetCycles_succ] at hz ⊢
    rw [ssetChains_d_ssetChainCoeffMap, hz, map_zero]

/-- The Hamel basis of `ℝ` over `ℚ` used for coefficient decomposition. -/
private abbrev hamel : Module.Basis (Module.Basis.ofVectorSpaceIndex ℚ ℝ) ℚ ℝ :=
  Module.Basis.ofVectorSpace ℚ ℝ

/-- The `i`-th rational Hamel coordinate, viewed as an additive map `ℝ → ℝ`. -/
private def hamelCoord (i : Module.Basis.ofVectorSpaceIndex ℚ ℝ) : ℝ →+ ℝ :=
  (algebraMap ℚ ℝ).toAddMonoidHom.comp
    ((Finsupp.lapply i).comp hamel.repr.toLinearMap).toAddMonoidHom

private theorem hamelCoord_apply (i : Module.Basis.ofVectorSpaceIndex ℚ ℝ) (x : ℝ) :
    hamelCoord i x = ((hamel.repr x i : ℚ) : ℝ) := rfl

private theorem sum_hamelCoord (x : ℝ) (S : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℝ))
    (hS : (hamel.repr x).support ⊆ S) :
    ∑ i ∈ S, hamel i * hamelCoord i x = x := by
  have h := hamel.linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hS _
    (fun i _ => zero_smul ℚ (hamel i))] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hamelCoord_apply, Rat.smul_def, mul_comm]

/-- Every real chain is a finite real combination of its rational Hamel-coordinate chains. -/
private theorem exists_hamel_decomposition {k : ℕ} (z : (ssetChains X).X k) :
    ∃ S : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℝ),
      z = ∑ i ∈ S, hamel i • ssetChainCoeffMap (hamelCoord i) k z := by
  let S := (ssetChainRepr X k z).support.biUnion
    (fun σ => (hamel.repr (ssetChainRepr X k z σ)).support)
  refine ⟨S, (ssetChainRepr X k).injective ?_⟩
  ext σ
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, ssetChainRepr_ssetChainCoeffMap]
  refine (sum_hamelCoord _ S ?_).symm
  by_cases hσ : σ ∈ (ssetChainRepr X k z).support
  · exact Finset.subset_biUnion_of_mem
      (fun σ => (hamel.repr (ssetChainRepr X k z σ)).support) hσ
  · rw [Finsupp.notMem_support_iff.mp hσ, map_zero, Finsupp.support_zero]
    exact Finset.empty_subset _

/-- A Hamel-coordinate chain becomes an integer chain after clearing denominators. -/
private theorem exists_integral_multiple {k : ℕ} (z : (ssetChains X).X k)
    (i : Module.Basis.ofVectorSpaceIndex ℚ ℝ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ σ, ∃ n : ℤ,
      ssetChainRepr X k ((N : ℝ) • ssetChainCoeffMap (hamelCoord i) k z) σ = n := by
  let q : X _⦋k⦌ → ℚ := fun σ => hamel.repr (ssetChainRepr X k z σ) i
  let N : ℕ := ∏ σ ∈ (ssetChainRepr X k z).support, (q σ).den
  refine ⟨N, Finset.prod_ne_zero_iff.mpr fun σ _ => (q σ).den_nz, fun σ => ?_⟩
  rw [map_smul, Finsupp.smul_apply, ssetChainRepr_ssetChainCoeffMap, hamelCoord_apply,
    smul_eq_mul]
  by_cases hσ : σ ∈ (ssetChainRepr X k z).support
  · obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun σ => (q σ).den) hσ
    refine ⟨m * (q σ).num, ?_⟩
    change (N : ℝ) * ((q σ : ℚ) : ℝ) = _
    rw [show N = (q σ).den * m from hm]
    have hq : ((q σ : ℚ) : ℝ) * ((q σ).den : ℝ) = (q σ).num := by
      exact_mod_cast Rat.mul_den_eq_num (q σ)
    push_cast
    calc ((q σ).den : ℝ) * (m : ℝ) * ((q σ : ℚ) : ℝ)
        = (m : ℝ) * (((q σ : ℚ) : ℝ) * ((q σ).den : ℝ)) := by ring
      _ = (m : ℝ) * ((q σ).num : ℝ) := by rw [hq]
  · refine ⟨0, ?_⟩
    rw [Finsupp.notMem_support_iff.mp hσ, map_zero, Finsupp.zero_apply]
    simp

/-- **Integer cycles detect real cohomology.** A real cochain whose Kronecker pairing vanishes on
every cycle with integer coefficients vanishes on every real cycle. -/
theorem ssetKronecker_eq_zero_of_integral_cycles {k : ℕ} (f : SSetCochain X k)
    (h : ∀ z ∈ ssetCycles X k, (∀ σ, ∃ n : ℤ, ssetChainRepr X k z σ = n) →
      ssetKronecker X k f z = 0)
    (z : (ssetChains X).X k) (hz : z ∈ ssetCycles X k) : ssetKronecker X k f z = 0 := by
  obtain ⟨S, hS⟩ := exists_hamel_decomposition z
  rw [hS, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul]
  obtain ⟨N, hN, hint⟩ := exists_integral_multiple z i
  have hc := ssetChainCoeffMap_mem_ssetCycles (hamelCoord i) hz
  have h0 := h _ ((ssetCycles X k).smul_mem (N : ℝ) hc) hint
  rw [map_smul, smul_eq_mul] at h0
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [(mul_eq_zero.mp h0).resolve_left hN', smul_zero]

/-- A real cohomology class whose Kronecker pairing vanishes on the classes of all integer
cycles is zero. -/
theorem ssetCohomology_eq_zero_of_integral_cycles {k : ℕ} (y : ssetCohomology X k)
    (h : ∀ (z : (ssetChains X).X k) (hz : z ∈ ssetCycles X k),
      (∀ σ, ∃ n : ℤ, ssetChainRepr X k z σ = n) →
        ssetKroneckerPairing X k y (ssetCycleClass k ⟨z, hz⟩) = 0) :
    y = 0 := by
  obtain ⟨f, rfl⟩ := ssetCocycleClass_surjective k y
  refine (ssetCocycleClass_eq_zero_iff_forall_cycles k f).mpr fun z hz => ?_
  refine ssetKronecker_eq_zero_of_integral_cycles (f : SSetCochain X k)
    (fun w hw hint => ?_) z hz
  rw [← ssetKroneckerPairing_apply k f ⟨w, hw⟩]
  exact h w hw hint

end IndexTheory.DeRham



noncomputable section

open CategoryTheory
open scoped Simplicial
open DifferentialGeometry.Topology

namespace IndexTheory.DeRham


variable {X : Type u} [TopologicalSpace X]

local notation "S" X => TopCat.toSSet.obj (TopCat.of X)

/-- Integral singular chains (donor model) as real simplicial chains with integer coefficients. -/
def intChainToReal (n : ℕ) : (integralSingularChains X).X n →+ (ssetChains (S X)).X n :=
  (ssetChainRepr (S X) n).symm.toLinearMap.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ)).comp
      (integralSingularChainRepr n X).toLinearMap.toAddMonoidHom)

theorem ssetChainRepr_intChainToReal (n : ℕ) (c : (integralSingularChains X).X n)
    (σ : (S X) _⦋n⦌) :
    ssetChainRepr (S X) n (intChainToReal n c) σ = (integralSingularChainRepr n X c σ : ℝ) := by
  simp [intChainToReal]

theorem intChainToReal_simplex (n : ℕ) (σ : integralSingularSimplex n X) :
    intChainToReal n (integralSimplexChain n σ) =
      (S X).ιChainComplex (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ (ULift.up 1) := by
  classical
  rw [← ssetChainRepr_symm_single]
  apply (ssetChainRepr (S X) n).injective
  rw [LinearEquiv.apply_symm_apply]
  ext τ
  rw [ssetChainRepr_intChainToReal, integralSingularChainRepr_simplex, Finsupp.single_apply,
    Finsupp.single_apply]
  split_ifs <;> simp

private theorem integralSingularChainRepr_symm_single (n : ℕ) (σ : integralSingularSimplex n X)
    (z : ℤ) : (integralSingularChainRepr n X).symm (Finsupp.single σ z) =
      z • integralSimplexChain n σ := by
  rw [LinearEquiv.symm_apply_eq, map_zsmul, integralSingularChainRepr_simplex,
    Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The integral-to-real chain map commutes with the boundary. -/
theorem intChainToReal_d (n : ℕ) (c : (integralSingularChains X).X (n + 1)) :
    (ssetChains (S X)).d (n + 1) n (intChainToReal (n + 1) c) =
      intChainToReal n ((integralSingularChains X).d (n + 1) n c) := by
  obtain ⟨p, rfl⟩ := (integralSingularChainRepr (n + 1) X).symm.surjective c
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single σ z =>
    simp only [integralSingularChainRepr_symm_single, map_zsmul, intChainToReal_simplex,
      integralSimplexChain_boundary, map_sum]
    exact congrArg (z • ·) (ssetChains_d_ι (X := S X) σ 1)

/-- Integral cochains (donor model) as real simplicial cochains. -/
def intCochainToReal (k : ℕ) (φ : integralSingularCochain k X) : SSetCochain (S X) k :=
  fun σ => ((φ (integralSimplexChain k σ)).down : ℝ)

/-- Evaluation of the real image of an integral cochain on the real image of an integral chain. -/
theorem ssetKronecker_intCochainToReal (k : ℕ) (φ : integralSingularCochain k X)
    (c : (integralSingularChains X).X k) :
    ssetKronecker (S X) k (intCochainToReal k φ) (intChainToReal k c) = ((φ c).down : ℝ) := by
  obtain ⟨p, rfl⟩ := (integralSingularChainRepr k X).symm.surjective c
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd, ULift.add_down, Int.cast_add]
  | single σ z =>
    simp only [integralSingularChainRepr_symm_single, map_zsmul, intChainToReal_simplex,
      zsmul_eq_mul]
    rw [ULift.mul_down, Int.cast_mul]
    refine congrArg₂ (· * ·) ?_ ((ssetKronecker_ι k _ σ 1).trans (one_mul _))
    simp

/-- **Cup–cap adjunction across the two models.** For an integral cochain `φ`, a real cochain `g`
and an integral chain `c`, `⟨φ ⌣ g, c⟩ = ⟨g, φ ⌢ c⟩`. -/
theorem ssetKronecker_cup_intChainToReal (k m : ℕ) (φ : integralSingularCochain k X)
    (g : SSetCochain (S X) m) (c : (integralSingularChains X).X (k + m)) :
    ssetKronecker (S X) (k + m) (ssetCupTo (k + m) rfl (intCochainToReal k φ) g)
        (intChainToReal (k + m) c) =
      ssetKronecker (S X) m g (intChainToReal m (integralSingularCapProduct k m φ c)) := by
  obtain ⟨p, rfl⟩ := (integralSingularChainRepr (k + m) X).symm.surjective c
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single σ z =>
    simp only [integralSingularChainRepr_symm_single, map_zsmul, intChainToReal_simplex,
      integralSingularCapProduct_simplex, zsmul_eq_mul]
    refine congrArg ((z : ℝ) * ·) ?_
    rw [ssetKronecker_ι, ssetKronecker_ι, one_mul, one_mul, ssetCupTo_apply]
    rfl

end IndexTheory.DeRham


noncomputable section

open Set TopologicalSpace
open DifferentialGeometry.Topology

namespace IndexTheory.Topology

variable {E X : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
private theorem mapsTo_id_compl_image {A : Set X} (K : Set (Aᶜ : Set X)) :
    MapsTo (ContinuousMap.id X) A
      ((⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) '' K)ᶜ := by
  rintro x hx ⟨y, _, hyx⟩
  have hy : (y : X) = x := hyx
  exact y.property (hy ▸ hx)

/-- **Integral Lefschetz surjectivity.** Let `A ⊆ X` be closed with complement charted on `E`,
and `μ ∈ H_{k+m}(X, A; ℤ)` a class whose image in `H_{k+m}(X, X ∖ p; ℤ)` generates it for every
`p ∉ A`. If every homology class of `X` comes from `X ∖ A`, then capping with `μ` maps
`H^k(X, A; ℤ)` onto `H_m(X; ℤ)`. -/
theorem surjective_integralRelativeCohomologyCapToAbsolute_of_interior
    {A : Set X} (hA : IsClosed A) [ChartedSpace E (Aᶜ : Set X)]
    (k m : ℕ) (hkm : k + m = Module.finrank ℝ E)
    (μ : integralRelativeHomology (k + m) A)
    (hμ : ∀ (p : X) (hp : p ∉ A), Function.Bijective (fun z : ℤ => z •
      integralRelativeHomologyMap (k + m) (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) A ({p}ᶜ : Set X) from
          fun _x hx hxp => hp ((mem_singleton_iff.mp hxp) ▸ hx)) μ))
    (hsurj : Function.Surjective (integralSingularHomologyMap m
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)))) :
    Function.Surjective (fun α : integralRelativeCohomology k A =>
      integralRelativeCohomologyCapToAbsolute A k m α μ) := by
  let U := (Aᶜ : Set X)
  let ι : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : Topology.IsOpenEmbedding ι := hA.isOpen_compl.isOpenEmbedding_subtypeVal
  let eK : ∀ K : Compacts U, integralRelativeHomology (k + m) (K : Set U)ᶜ ≃
      integralRelativeHomology (k + m) (ι '' (K : Set U))ᶜ := fun K =>
    Equiv.ofBijective _ (integralRelativeHomologyMap_bijective_of_isOpenEmbedding (k + m) ι hι K)
  let cU : ∀ K : Compacts U, integralRelativeHomology (k + m) (K : Set U)ᶜ := fun K =>
    (eK K).symm (integralRelativeHomologyMap (k + m) (ContinuousMap.id X)
      (mapsTo_id_compl_image (K : Set U)) μ)
  have heK : ∀ K, eK K (cU K) = integralRelativeHomologyMap (k + m) (ContinuousMap.id X)
      (mapsTo_id_compl_image (K : Set U)) μ := fun K => (eK K).apply_symm_apply _
  have hcU : ∀ (K L : Compacts U) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id U)
        (show (L : Set U)ᶜ ⊆ (K : Set U)ᶜ from compl_subset_compl.mpr h) (cU L) = cU K := by
    intro K L h
    apply (eK K).injective
    rw [heK K]
    change integralRelativeHomologyMap (k + m) ι _
        (integralRelativeHomologyMap (k + m) (ContinuousMap.id U) _ (cU L)) = _
    have h1 := LinearMap.congr_fun (integralRelativeHomologyMap_comp (k + m)
      (ContinuousMap.id U) ι (show MapsTo (ContinuousMap.id U) (L : Set U)ᶜ (K : Set U)ᶜ from
        compl_subset_compl.mpr h)
      (mapsTo_iff_image_subset.mpr (image_compl_subset hι.injective))) (cU L)
    have h2 := LinearMap.congr_fun (integralRelativeHomologyMap_comp (k + m) ι
      (ContinuousMap.id X)
      (mapsTo_iff_image_subset.mpr (image_compl_subset hι.injective))
      (show MapsTo (ContinuousMap.id X) (ι '' (L : Set U))ᶜ (ι '' (K : Set U))ᶜ from
        compl_subset_compl.mpr (image_mono h))) (cU L)
    rw [LinearMap.comp_apply] at h1 h2
    rw [← h1]
    erw [h2]
    change integralRelativeHomologyMap (k + m) (ContinuousMap.id X) _ (eK L (cU L)) = _
    rw [heK L]
    have h3 := LinearMap.congr_fun (integralRelativeHomologyMap_comp (k + m)
      (ContinuousMap.id X) (ContinuousMap.id X) (mapsTo_id_compl_image (L : Set U))
      (show MapsTo (ContinuousMap.id X) (ι '' (L : Set U))ᶜ (ι '' (K : Set U))ᶜ from
        compl_subset_compl.mpr (image_mono h))) μ
    rw [LinearMap.comp_apply] at h3
    rw [← h3]
    rfl
  have hpU : ∀ p : U, Function.Bijective (fun z : ℤ => z • cU {p}) := by
    intro p
    apply (integralRelativeHomology_generator_bijective_iff_of_isOpenEmbedding (k + m) ι hι p
      (cU {p}) _ rfl).mpr
    have hsing : MapsTo (ContinuousMap.id X) (ι '' ({p} : Set U))ᶜ ({ι p}ᶜ : Set X) := by
      intro x hx hxp
      exact hx ⟨p, rfl, (mem_singleton_iff.mp hxp).symm⟩
    have h1 := LinearMap.congr_fun (integralRelativeHomologyMap_comp (k + m) ι
      (ContinuousMap.id X)
      (mapsTo_iff_image_subset.mpr (image_compl_subset hι.injective)) hsing) (cU {p})
    rw [LinearMap.comp_apply] at h1
    erw [h1]
    change Function.Bijective (fun z : ℤ => z • integralRelativeHomologyMap (k + m)
      (ContinuousMap.id X) hsing (eK {p} (cU {p})))
    rw [heK {p}]
    have h2 := LinearMap.congr_fun (integralRelativeHomologyMap_comp (k + m)
      (ContinuousMap.id X) (ContinuousMap.id X) (mapsTo_id_compl_image ({p} : Set U)) hsing) μ
    rw [LinearMap.comp_apply] at h2
    rw [← h2]
    exact hμ (ι p) p.property
  obtain ⟨D, ⟨hD, hDbij⟩, -⟩ :=
    exists_unique_integralCompactlySupportedCohomology_cap_bijective_of_chartedSpace
      (E := E) (X := U) k m hkm cU hcU hpU
  intro z
  obtain ⟨w, rfl⟩ := hsurj z
  obtain ⟨ξ, hξ⟩ := hDbij.2 w
  obtain ⟨K, α, rfl⟩ := integralCompactlySupportedCohomology_exists_representative k ξ
  rw [hD] at hξ
  obtain ⟨β, hβ⟩ := (integralRelativeCohomologyMap_bijective_of_isOpenEmbedding k ι hι K).2 α
  refine ⟨integralRelativeCohomologyMap k (ContinuousMap.id X)
    (mapsTo_id_compl_image (K : Set U)) β, ?_⟩
  have hnat1 := integralRelativeCohomologyCapToAbsolute_natural k m (ContinuousMap.id X)
    (mapsTo_id_compl_image (K : Set U)) β μ
  rw [integralSingularHomologyMap_id, LinearMap.id_apply] at hnat1
  change integralRelativeCohomologyCapToAbsolute A k m _ μ = _
  rw [hnat1, ← heK K]
  have hnat2 := integralRelativeCohomologyCapToAbsolute_natural k m ι
    (mapsTo_iff_image_subset.mpr (image_compl_subset hι.injective)) β (cU K)
  rw [hβ, hξ] at hnat2
  exact hnat2.symm

end IndexTheory.Topology


-- ===== right radical (new) =====
namespace IndexTheory.DeRham

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry.Topology
open scoped Simplicial

section RightRadical

variable {X : Type} [TopologicalSpace X]

theorem intChainToReal_injective (n : ℕ) :
    Function.Injective (intChainToReal (X := X) n) := by
  intro c d h
  apply (integralSingularChainRepr n X).injective
  ext σ
  have h1 := congrArg (fun w => ssetChainRepr (TopCat.toSSet.obj (TopCat.of X)) n w σ) h
  simp only [ssetChainRepr_intChainToReal] at h1
  exact_mod_cast h1

theorem exists_intChainToReal_eq (n : ℕ) (w : (ssetChains (TopCat.toSSet.obj (TopCat.of X))).X n)
    (hw : ∀ σ, ∃ z : ℤ, ssetChainRepr (TopCat.toSSet.obj (TopCat.of X)) n w σ = z) :
    ∃ c, intChainToReal n c = w := by
  refine ⟨(integralSingularChainRepr n X).symm
    (Finsupp.mapRange (fun r : ℝ => ⌊r⌋) (by simp)
      (ssetChainRepr (TopCat.toSSet.obj (TopCat.of X)) n w)), ?_⟩
  apply (ssetChainRepr (TopCat.toSSet.obj (TopCat.of X)) n).injective
  ext σ
  rw [ssetChainRepr_intChainToReal, LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]
  obtain ⟨z, hz⟩ := hw σ
  rw [hz, Int.floor_intCast]

private theorem mem_ker_sc_of_real_cycle (m : ℕ) (w : (integralSingularChains X).X m)
    (hw : intChainToReal m w ∈ ssetCycles (TopCat.toSSet.obj (TopCat.of X)) m) :
    w ∈ LinearMap.ker ((integralSingularChains X).sc m).g.hom := by
  cases m with
  | zero =>
    change ((integralSingularChains X).d 0 ((ComplexShape.down ℕ).next 0)).hom w = 0
    rw [ChainComplex.next_nat_zero, (integralSingularChains X).shape 0 0 (by simp)]
    rfl
  | succ j =>
    change ((integralSingularChains X).d (j + 1) ((ComplexShape.down ℕ).next (j + 1))).hom w = 0
    rw [ChainComplex.next_nat_succ]
    apply intChainToReal_injective
    rw [← intChainToReal_d, map_zero]
    exact mem_ssetCycles_succ.mp hw

private theorem exists_d_succ_of_d_prev {C : ChainComplex (ModuleCat.{0} ℤ) ℕ} (m j : ℕ)
    (hj : j = m + 1) (b : C.X j) :
    ∃ b' : C.X (m + 1), (C.d (m + 1) m).hom b' = (C.d j m).hom b := by
  subst hj
  exact ⟨b, rfl⟩

private theorem d_succ_eq_zero_of_d_next {C : CochainComplex (ModuleCat.{0} ℤ) ℕ} (k j : ℕ)
    (hj : j = k + 1) (φ : C.X k) (h : (C.d k j).hom φ = 0) : (C.d k (k + 1)).hom φ = 0 := by
  subst hj
  exact h

/-- The real image of the absolute representative of a relative integral cocycle is a relative
real cochain. -/
private theorem intCochainToReal_mem_ssetRelativeCochains {A : Set X} (k : ℕ)
    (φ : (integralRelativeCochains A).X k) :
    intCochainToReal k ((integralRelativeCochainInclusion A).f k φ) ∈
      ssetRelativeCochains (DifferentialGeometry.Topology.SingularPair.pair (TopCat.of X) A) k := by
  apply (mem_ssetRelativeCochains _ k _).mpr
  funext τ
  let ψ : integralSingularCochain k X := (integralRelativeCochainInclusion A).f k φ
  have h0 : integralSingularCochainPullback k (singularSubspaceInclusion A) ψ = 0 :=
    congrArg (fun F => (F.f k).hom φ) (integralRelativeCochainInclusion_comp A)
  let τ' : integralSingularSimplex k (A : Set X) := τ
  have h1 : ψ ((integralSingularChainMap (singularSubspaceInclusion A)).f k
      (integralSimplexChain k τ')) = 0 := LinearMap.congr_fun h0 (integralSimplexChain k τ')
  rw [integralSimplexChain_map k (singularSubspaceInclusion A) τ'] at h1
  change ((ψ (integralSimplexChain k
    (integralSingularSimplexMap k (singularSubspaceInclusion A) τ'))).down : ℝ) = 0
  rw [h1]
  simp

/-- The real image of an absolute integral cocycle is a real cocycle. -/
private theorem ssetCoboundary_intCochainToReal_eq_zero (k : ℕ)
    (φ : integralSingularCochain k X)
    (hφ : integralSingularCoboundary X k (k + 1) φ = 0) :
    ssetCoboundary (TopCat.toSSet.obj (TopCat.of X)) k (intCochainToReal k φ) = 0 := by
  funext σ
  have h := ssetKronecker_ssetCoboundary k (intCochainToReal k φ)
    (intChainToReal (k + 1) (integralSimplexChain (k + 1) σ))
  rw [intChainToReal_d, ssetKronecker_intCochainToReal, intChainToReal_simplex,
    ssetKronecker_ι, one_mul] at h
  rw [h]
  have h2 := LinearMap.congr_fun hφ (integralSimplexChain (k + 1) σ)
  change φ ((integralSingularChains X).d (k + 1) k (integralSimplexChain (k + 1) σ)) = 0 at h2
  rw [h2]
  simp

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- Integral step: every integral cycle is homologous to the cap product of a relative integral
cocycle with the relative fundamental cycle. -/
private theorem exists_relative_cocycle_cap_homologous [T2Space X]
    {A : Set X} (hA : IsClosed A) [ChartedSpace E (Aᶜ : Set X)]
    (k m : ℕ) (hkm : k + m = Module.finrank ℝ E)
    (c : (integralSingularChains X).X (k + m))
    (hc : (integralRelativeChainSequence A).g.f (k + m) c ∈
      LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom)
    (hgen : ∀ (p : X) (hp : p ∉ A), Function.Bijective (fun z : ℤ => z •
      integralRelativeHomologyMap (k + m) (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) A ({p}ᶜ : Set X) from
          fun _x hx hxp => hp ((mem_singleton_iff.mp hxp) ▸ hx))
        (moduleHomologyClass ((integralRelativeChains A).sc (k + m)) ⟨_, hc⟩)))
    (hsurj : Function.Surjective (integralSingularHomologyMap m
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X))))
    (w : (integralSingularChains X).X m)
    (hw : w ∈ LinearMap.ker ((integralSingularChains X).sc m).g.hom) :
    ∃ φ : LinearMap.ker ((integralRelativeCochains A).sc k).g.hom,
      ∃ b : (integralSingularChains X).X (m + 1),
        (integralSingularChains X).d (m + 1) m b =
          integralRelativeCapProductToAbsolute A k m φ.val
            ((integralRelativeChainSequence A).g.f (k + m) c) - w := by
  obtain ⟨β, hβ⟩ := IndexTheory.Topology.surjective_integralRelativeCohomologyCapToAbsolute_of_interior
    hA k m hkm _ hgen hsurj (moduleHomologyClass _ ⟨w, hw⟩)
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective _ β
  change integralRelativeCohomologyCapToAbsolute A k m _ _ = _ at hβ
  erw [integralRelativeCohomologyCapToAbsolute_class] at hβ
  obtain ⟨b, hb⟩ := (moduleHomologyClass_eq_iff _ _ _).mp hβ
  rw [integralRelativeCapToAbsoluteCycleMap_apply] at hb
  obtain ⟨b', hb'⟩ := exists_d_succ_of_d_prev (C := integralSingularChains X) m _
    (ChainComplex.prev ℕ m) b
  exact ⟨φ, b', hb'.trans hb⟩

private theorem integralSingularCoboundary_inclusion_eq_zero {A : Set X} (k : ℕ)
    (φ : LinearMap.ker ((integralRelativeCochains A).sc k).g.hom) :
    integralSingularCoboundary X k (k + 1)
      ((integralRelativeCochainInclusion A).f k φ.val) = 0 := by
  have h1 := d_succ_eq_zero_of_d_next (C := integralRelativeCochains A) k _
    (CochainComplex.next ℕ k) φ.val (LinearMap.mem_ker.mp φ.property)
  have h2 := congrArg (fun F => (F).hom φ.val)
    ((integralRelativeCochainInclusion A).comm k (k + 1))
  change ((integralSingularCochains X).d k (k + 1)).hom
      ((integralRelativeCochainInclusion A).f k φ.val) =
    ((integralRelativeCochainInclusion A).f (k + 1)).hom
      (((integralRelativeCochains A).d k (k + 1)).hom φ.val) at h2
  rw [h1, map_zero] at h2
  exact h2

/-- The real relative cocycle determined by an integral relative cocycle. -/
private def relCocycleOfIntegral {A : Set X} (k : ℕ)
    (φ : LinearMap.ker ((integralRelativeCochains A).sc k).g.hom) :
    (ssetRelativeCoboundary (DifferentialGeometry.Topology.SingularPair.pair (TopCat.of X) A) k).ker :=
  ⟨⟨intCochainToReal k ((integralRelativeCochainInclusion A).f k φ.val),
      intCochainToReal_mem_ssetRelativeCochains k φ.val⟩, by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [ssetRelativeCoboundary_coe]
    exact ssetCoboundary_intCochainToReal_eq_zero k _
      (integralSingularCoboundary_inclusion_eq_zero k φ)⟩

open DifferentialGeometry.Topology.SingularPair in
private theorem lefschetz_relCocycleOfIntegral {A : Set X} (k m : ℕ)
    (c : (integralSingularChains X).X (k + m))
    (hcℝ : ((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (k + m)
        (intChainToReal (k + m) c) ∈
      complexCycles ((pair (TopCat.of X) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (k + m))
    (φ : LinearMap.ker ((integralRelativeCochains A).sc k).g.hom)
    (g : (ssetCoboundary (pair (TopCat.of X) A).right m).ker) :
    ssetLefschetzPairing (pair (TopCat.of X) A) k m (k + m) rfl
        (complexCycleClass _ (k + m) ⟨_, hcℝ⟩) (ssetRelativeCocycleClass _ k
          (relCocycleOfIntegral k φ)) (ssetCocycleClass m g) =
      ssetKronecker _ (k + m) (ssetCupTo (k + m) rfl
        (intCochainToReal k ((integralRelativeCochainInclusion A).f k φ.val))
        g.1)
        (intChainToReal (k + m) c) := by
  rw [ssetLefschetzPairing_apply, ssetRelativeCohomologyCup_class,
    ssetRelativeKroneckerPairing_apply]
  exact ssetRelativeKronecker_projection _ (k + m) _ _

private theorem kronecker_intChainToReal_of_homologous {A : Set X} (k m : ℕ)
    (c : (integralSingularChains X).X (k + m))
    (φ : LinearMap.ker ((integralRelativeCochains A).sc k).g.hom)
    (w : (integralSingularChains X).X m) (b : (integralSingularChains X).X (m + 1))
    (hb : (integralSingularChains X).d (m + 1) m b =
      integralRelativeCapProductToAbsolute A k m φ.val
        ((integralRelativeChainSequence A).g.f (k + m) c) - w)
    (g : (ssetCoboundary (TopCat.toSSet.obj (TopCat.of X)) m).ker) :
    ssetKronecker _ m (g : SSetCochain _ m) (intChainToReal m w) =
      ssetKronecker _ (k + m) (ssetCupTo (k + m) rfl
        (intCochainToReal k ((integralRelativeCochainInclusion A).f k φ.val)) g)
        (intChainToReal (k + m) c) := by
  erw [integralRelativeCapProductToAbsolute_π] at hb
  have hw : w = integralSingularCapProduct k m
      ((integralRelativeCochainInclusion A).f k φ.val) c -
        (integralSingularChains X).d (m + 1) m b := by
    rw [hb, sub_sub_cancel]
  have hg : ssetCoboundary (TopCat.toSSet.obj (TopCat.of X)) m (g : SSetCochain _ m) = 0 :=
    LinearMap.mem_ker.mp g.property
  rw [hw, map_sub, map_sub, ← intChainToReal_d, ← ssetKronecker_ssetCoboundary]
  erw [hg]
  rw [map_zero, LinearMap.zero_apply, sub_zero]
  exact (ssetKronecker_cup_intChainToReal k m _ _ c).symm

open DifferentialGeometry.Topology.SingularPair in
/-- **Right radical of the real Lefschetz pairing.** Let `A ⊆ X` be closed with complement
charted on `E`, and `c` an integral relative cycle of `(X, A)` in degree `k + m = dim E` whose
class generates the local homology at every point outside `A`. Suppose every integral homology
class of `X` comes from `X ∖ A`. Then a real class `y ∈ Hᵐ(X; ℝ)` with `⟨x ⌣ y, [c]⟩ = 0` for all
`x ∈ Hᵏ(X, A; ℝ)` is zero; here `[c]` is the real relative class of `c`. -/
theorem ker_flip_ssetLefschetzPairing_eq_bot_of_integral [T2Space X]
    {A : Set X} (hA : IsClosed A) [ChartedSpace E (Aᶜ : Set X)]
    (k m : ℕ) (hkm : k + m = Module.finrank ℝ E)
    (c : (integralSingularChains X).X (k + m))
    (hc : (integralRelativeChainSequence A).g.f (k + m) c ∈
      LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom)
    (hcℝ : ((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (k + m)
        (intChainToReal (k + m) c) ∈
      complexCycles ((pair (TopCat.of X) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (k + m))
    (hgen : ∀ (p : X) (hp : p ∉ A), Function.Bijective (fun z : ℤ => z •
      integralRelativeHomologyMap (k + m) (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) A ({p}ᶜ : Set X) from
          fun _x hx hxp => hp ((mem_singleton_iff.mp hxp) ▸ hx))
        (moduleHomologyClass ((integralRelativeChains A).sc (k + m)) ⟨_, hc⟩)))
    (hsurj : Function.Surjective (integralSingularHomologyMap m
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)))) :
    LinearMap.ker (ssetLefschetzPairing (pair (TopCat.of X) A) k m (k + m) rfl
      (complexCycleClass _ (k + m) ⟨_, hcℝ⟩)).flip = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  obtain ⟨g, rfl⟩ := ssetCocycleClass_surjective m y
  apply ssetCohomology_eq_zero_of_integral_cycles
  intro w hw hint
  obtain ⟨wℤ, rfl⟩ := exists_intChainToReal_eq m w hint
  obtain ⟨φ, b, hb⟩ := exists_relative_cocycle_cap_homologous hA k m hkm c hc hgen hsurj wℤ
    (mem_ker_sc_of_real_cycle m wℤ hw)
  rw [ssetKroneckerPairing_apply]
  change ssetKronecker _ m g.1 (intChainToReal m wℤ) = 0
  refine (kronecker_intChainToReal_of_homologous k m c φ wℤ b hb g).trans ?_
  refine (lefschetz_relCocycleOfIntegral k m c hcℝ φ g).symm.trans ?_
  exact LinearMap.congr_fun (LinearMap.mem_ker.mp hy) _

end RightRadical


end IndexTheory.DeRham

namespace IndexTheory.Topology

open Set Function Topology
open DifferentialGeometry.Topology

section CollarPush

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (r : C(X, ℝ)) {a : ℝ}
  (c : C(Y × Icc (0 : ℝ) a, X)) (hc : IsEmbedding c)

private theorem collarPush_mem {b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (t : unitInterval)
    (q : Icc (0 : ℝ) a) : max q.val (t.val * b) ∈ Icc (0 : ℝ) a := by
  have ht0 := t.property.1
  have ht1 := t.property.2
  refine ⟨le_max_of_le_left q.property.1, max_le q.property.2 ?_⟩
  nlinarith

open Classical in
/-- Push the collar coordinate up to at least `t * b`; points outside the collar are fixed. -/
private def collarPush {b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (p : unitInterval × X) : X :=
  if hx : p.2 ∈ range c then
    c ((hc.toHomeomorph.symm ⟨p.2, hx⟩).1,
      ⟨max (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val (p.1.val * b),
        collarPush_mem hb0 hba p.1 (hc.toHomeomorph.symm ⟨p.2, hx⟩).2⟩)
  else p.2

private theorem collar_apply_symm' (x : X) (hx : x ∈ range c) :
    c (hc.toHomeomorph.symm ⟨x, hx⟩) = x :=
  congrArg Subtype.val (hc.toHomeomorph.apply_symm_apply ⟨x, hx⟩)

variable (hr : ∀ q, r (c q) = q.2.val)
include hr

private theorem collarPush_eq_self {b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (p : unitInterval × X)
    (hx : p.2 ∈ range c) (hle : p.1.val * b ≤ r p.2) : collarPush c hc hb0 hba p = p.2 := by
  simp only [collarPush, dite_eq_left hx]
  have hs : (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val = r p.2 := by
    rw [← hr, collar_apply_symm' c hc p.2 hx]
  have hq : ((hc.toHomeomorph.symm ⟨p.2, hx⟩).1,
      (⟨max (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val (p.1.val * b),
        collarPush_mem hb0 hba p.1 (hc.toHomeomorph.symm ⟨p.2, hx⟩).2⟩ : Icc (0 : ℝ) a)) =
      hc.toHomeomorph.symm ⟨p.2, hx⟩ := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change max (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val (p.1.val * b) =
      (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val
    rw [hs]
    exact max_eq_left hle
  rw [hq, collar_apply_symm' c hc p.2 hx]

private theorem collarPush_height {b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (p : unitInterval × X)
    (hx : p.2 ∈ range c) : r (collarPush c hc hb0 hba p) = max (r p.2) (p.1.val * b) := by
  simp only [collarPush, dite_eq_left hx]
  rw [hr]
  change max (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val (p.1.val * b) = _
  rw [← hr, collar_apply_symm' c hc p.2 hx]

include hc in
/-- A collar gives a homotopy from the identity to a map into the superlevel set `{b ≤ r}`. -/
theorem exists_homotopic_id_superlevel (hrange : range c = {x | r x ≤ a})
    (hn : ∀ x, 0 ≤ r x) {b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) :
    ∃ f : C(X, X), (ContinuousMap.id X).Homotopic f ∧ ∀ x, b ≤ r (f x) := by
  have hcont : Continuous (collarPush c hc hb0 hba) := by
    rw [← continuousOn_univ]
    have hcover : (univ ×ˢ {x | r x ≤ a} ∪ univ ×ˢ {x | a ≤ r x} : Set (unitInterval × X)) =
        univ := by
      apply eq_univ_of_forall
      rintro ⟨t, x⟩
      rcases le_total (r x) a with h | h
      · exact Or.inl ⟨mem_univ _, h⟩
      · exact Or.inr ⟨mem_univ _, h⟩
    rw [← hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_univ.prod (isClosed_le r.continuous continuous_const))
      (isClosed_univ.prod (isClosed_le continuous_const r.continuous))
    · rw [← hrange, continuousOn_iff_continuous_domRestrict]
      have heq : (univ ×ˢ range c).domRestrict (collarPush c hc hb0 hba) =
          fun p => c ((hc.toHomeomorph.symm ⟨p.val.2, p.property.2⟩).1,
            ⟨max (hc.toHomeomorph.symm ⟨p.val.2, p.property.2⟩).2.val (p.val.1.val * b),
              collarPush_mem hb0 hba p.val.1 (hc.toHomeomorph.symm ⟨p.val.2, p.property.2⟩).2⟩) := by
        funext p
        simp only [domRestrict_apply, collarPush, dite_eq_left p.property.2]
      rw [heq]
      have hw : Continuous fun p : (univ ×ˢ range c : Set (unitInterval × X)) =>
          hc.toHomeomorph.symm ⟨p.val.2, p.property.2⟩ :=
        hc.toHomeomorph.symm.continuous.comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      refine c.continuous.comp ((continuous_fst.comp hw).prodMk (Continuous.subtype_mk ?_ _))
      exact (continuous_subtype_val.comp (continuous_snd.comp hw)).max
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul
          continuous_const)
    · refine continuous_snd.continuousOn.congr ?_
      rintro ⟨t, x⟩ ⟨_, hx⟩
      change a ≤ r x at hx
      by_cases hxc : x ∈ range c
      · refine collarPush_eq_self r c hc hr hb0 hba (t, x) hxc ?_
        have ht1 := t.property.2
        have ht0 := t.property.1
        change t.val * b ≤ r x
        nlinarith
      · simp only [collarPush, dite_eq_right hxc]
  refine ⟨⟨fun x => collarPush c hc hb0 hba (1, x),
    hcont.comp (continuous_const.prodMk continuous_id)⟩, ⟨?_⟩, fun x => ?_⟩
  · exact
      { toFun := fun p => collarPush c hc hb0 hba p
        continuous_toFun := hcont
        map_zero_left := fun x => by
          by_cases hxc : x ∈ range c
          · refine collarPush_eq_self r c hc hr hb0 hba (0, x) hxc ?_
            change (0 : ℝ) * b ≤ r x
            rw [zero_mul]
            exact hn x
          · simp only [collarPush, dite_eq_right hxc]
            rfl
        map_one_left := fun _ => rfl }
  · change b ≤ r (collarPush c hc hb0 hba (1, x))
    by_cases hxc : x ∈ range c
    · rw [collarPush_height r c hc hr hb0 hba (1, x) hxc]
      change b ≤ max (r x) (1 * b)
      rw [one_mul]
      exact le_max_right _ _
    · simp only [collarPush, dite_eq_right hxc]
      have hx : ¬ r x ≤ a := fun h => hxc (by rw [hrange]; exact h)
      linarith

end CollarPush

/-- If the identity is homotopic to a map into an open set `U`, every integral homology class
comes from `U`. -/
theorem surjective_integralSingularHomologyMap_of_homotopic {X : Type} [TopologicalSpace X]
    (U : Set X) (f : C(X, X)) (hf : (ContinuousMap.id X).Homotopic f) (hfU : ∀ x, f x ∈ U)
    (m : ℕ) :
    Function.Surjective (integralSingularHomologyMap m
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))) := by
  let f' : C(X, U) := ⟨fun x => ⟨f x, hfU x⟩, (f.continuous.subtype_mk _)⟩
  have hcomp : (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp f' = f := rfl
  intro z
  refine ⟨integralSingularHomologyMap m f' z, ?_⟩
  rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, hcomp,
    ← integralSingularHomologyMap_homotopic m hf, integralSingularHomologyMap_id,
    LinearMap.id_apply]

end IndexTheory.Topology

namespace IndexTheory.DeRham

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

section ManifoldRightRadical

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]

/-- The interior of a manifold with boundary, as the complement of the boundary, is charted on
the model vector space. -/
@[reducible]
def boundaryComplChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (((𝓡∂ (n + 1)).boundary M)ᶜ : Set M) := by
  rw [ModelWithCorners.compl_boundary]
  exact DifferentialGeometry.Manifold.interiorChartedSpace (𝓡∂ (n + 1)) ∞
    (M := DifferentialGeometry.Manifold.intrinsicInterior (𝓡∂ (n + 1)) ∞ (by simp) (M := M))

open DifferentialGeometry.Topology.SingularPair in
/-- **Right radical of the real Lefschetz pairing on a compact manifold with boundary.** Let `c`
be an integral relative cycle of `(M, ∂M)` in the top degree whose class generates the local
homology at every interior point. Then a real class `y ∈ Hᵐ(M; ℝ)` with `⟨x ⌣ y, [c]⟩ = 0` for all
`x ∈ Hᵏ(M, ∂M; ℝ)` is zero. -/
theorem ker_flip_ssetLefschetzPairing_boundary_eq_bot (k m : ℕ) (hkm : k + m = n + 1)
    (c : (integralSingularChains M).X (k + m))
    (hc : (integralRelativeChainSequence ((𝓡∂ (n + 1)).boundary M)).g.f (k + m) c ∈
      LinearMap.ker ((integralRelativeChains ((𝓡∂ (n + 1)).boundary M)).sc (k + m)).g.hom)
    (hcℝ : ((pair (TopCat.of M) ((𝓡∂ (n + 1)).boundary M)).chainComplexπ
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f (k + m) (intChainToReal (k + m) c) ∈
      complexCycles ((pair (TopCat.of M) ((𝓡∂ (n + 1)).boundary M)).chainComplex
        (ModuleCat.of ℝ (ULift.{0} ℝ))) (k + m))
    (hgen : ∀ (p : M) (hp : p ∉ (𝓡∂ (n + 1)).boundary M), Function.Bijective (fun z : ℤ => z •
      integralRelativeHomologyMap (k + m) (ContinuousMap.id M)
        (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({p}ᶜ : Set M) from
          fun _x hx hxp => hp ((mem_singleton_iff.mp hxp) ▸ hx))
        (moduleHomologyClass ((integralRelativeChains ((𝓡∂ (n + 1)).boundary M)).sc (k + m))
          ⟨_, hc⟩))) :
    LinearMap.ker (ssetLefschetzPairing (pair (TopCat.of M) ((𝓡∂ (n + 1)).boundary M)) k m
      (k + m) rfl (complexCycleClass _ (k + m) ⟨_, hcℝ⟩)).flip = ⊥ := by
  let _ := boundaryComplChartedSpace (n := n) (M := M)
  have hA : IsClosed ((𝓡∂ (n + 1)).boundary M) :=
    (𝓡∂ (n + 1)).isClosed_boundary (n := ∞) (by simp)
  have hkm' : k + m = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin]
    exact hkm
  obtain ⟨r, hrn, hrzero, a, ha, c', hc', _, hcr, hrange⟩ :=
    IndexTheory.Topology.exists_definingFunction_boundary_collar (n := n) (M := M)
  obtain ⟨f, hf, hfa⟩ := IndexTheory.Topology.exists_homotopic_id_superlevel r c'
    hc'.isEmbedding hcr hrange hrn ha.le le_rfl
  have hfU : ∀ x, f x ∈ (((𝓡∂ (n + 1)).boundary M)ᶜ : Set M) := by
    intro x hx
    have h0 : r (f x) = 0 := (hrzero (f x)).mpr hx
    linarith [hfa x]
  exact ker_flip_ssetLefschetzPairing_eq_bot_of_integral (E := EuclideanSpace ℝ (Fin (n + 1)))
    hA k m hkm' c hc hcℝ hgen
    (IndexTheory.Topology.surjective_integralSingularHomologyMap_of_homotopic _ f hf hfU m)

end ManifoldRightRadical

end IndexTheory.DeRham

namespace IndexTheory.DeRham

open DifferentialGeometry.Topology DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff

/-- **Signature form on a compact four-manifold with boundary.** For an integral relative
fundamental cycle `c` of `(M, ∂M)` (its class generates the local homology at every interior
point), the descended cup pairing on `range (H²(M, ∂M; ℝ) → H²(M; ℝ))` against the real class
of `c` is a symmetric nondegenerate form on a finite-dimensional space. -/
theorem boundaryImageCupPairing_two_nondegenerate_of_fundamentalCycle
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [CompactSpace M]
    (c : (integralSingularChains M).X 4)
    (hc : (integralRelativeChainSequence ((𝓡∂ 4).boundary M)).g.f 4 c ∈
      LinearMap.ker ((integralRelativeChains ((𝓡∂ 4).boundary M)).sc 4).g.hom)
    (hcℝ : ((pair (TopCat.of M) ((𝓡∂ 4).boundary M)).chainComplexπ
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f 4 (intChainToReal 4 c) ∈
      complexCycles ((pair (TopCat.of M) ((𝓡∂ 4).boundary M)).chainComplex
        (ModuleCat.of ℝ (ULift.{0} ℝ))) 4)
    (hgen : ∀ (p : M) (hp : p ∉ (𝓡∂ 4).boundary M), Function.Bijective (fun z : ℤ => z •
      integralRelativeHomologyMap 4 (ContinuousMap.id M)
        (show Set.MapsTo (ContinuousMap.id M) ((𝓡∂ 4).boundary M) ({p}ᶜ : Set M) from
          fun _x hx hxp => hp ((Set.mem_singleton_iff.mp hxp) ▸ hx))
        (moduleHomologyClass ((integralRelativeChains ((𝓡∂ 4).boundary M)).sc 4) ⟨_, hc⟩))) :
    FiniteDimensional ℝ
        (ssetRelativeToAbsoluteCohomology (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2).range ∧
      (ssetImageCupPairing (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2
        (complexCycleClass _ 4 ⟨_, hcℝ⟩)).IsSymm ∧
      (ssetImageCupPairing (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2
        (complexCycleClass _ 4 ⟨_, hcℝ⟩)).Nondegenerate :=
  boundaryImageCupPairing_two_finiteDimensional_isSymm_nondegenerate _
    (ker_flip_ssetLefschetzPairing_boundary_eq_bot (n := 3) 2 2 rfl c hc hcℝ hgen)

end IndexTheory.DeRham


namespace IndexTheory.Topology

open Set TopologicalSpace
open DifferentialGeometry.Topology

section RelativeFundamentalClass

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private theorem integralRelativeHomologyMap_comp_apply_of_eq (n : ℕ) (f : C(X, Y)) (g : C(Y, Z))
    (h : C(X, Z)) {A : Set X} {B : Set Y} {D : Set Z} (hf : MapsTo f A B) (hg : MapsTo g B D)
    (hh : MapsTo h A D) (heq : g.comp f = h) (x : integralRelativeHomology n A) :
    integralRelativeHomologyMap n g hg (integralRelativeHomologyMap n f hf x) =
      integralRelativeHomologyMap n h hh x := by
  subst heq
  exact (LinearMap.congr_fun (integralRelativeHomologyMap_comp n f g hf hg) x).symm

private theorem bijective_integralRelativeHomologyMap_id_of_eq (n : ℕ) {A B : Set X}
    (h : A = B) (hAB : MapsTo (ContinuousMap.id X) A B) :
    Function.Bijective (integralRelativeHomologyMap n (ContinuousMap.id X) hAB) := by
  subst h
  rw [integralRelativeHomologyMap_id]
  exact Function.bijective_id

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The superlevel set `{b ≤ r}` as a compact subset of the complement of `A = {r = 0}`. -/
def superlevelCompacts {A : Set X} (r : C(X, ℝ)) (hrA : ∀ x, x ∈ A ↔ r x = 0)
    (hcpt : ∀ b : ℝ, 0 < b → IsCompact {x | b ≤ r x}) (b : ℝ) (hb : 0 < b) :
    Compacts (Aᶜ : Set X) :=
  ⟨Set.ofPred (fun y : (Aᶜ : Set X) => b ≤ r y.val), by
    rw [Subtype.isCompact_iff]
    have himg : ((↑) : (Aᶜ : Set X) → X) '' Set.ofPred (fun y : (Aᶜ : Set X) => b ≤ r y.val) =
        {x | b ≤ r x} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        refine ⟨⟨x, fun hxA => ?_⟩, hx, rfl⟩
        have h0 := (hrA x).mp hxA
        change b ≤ r x at hx
        linarith
    rw [himg]
    exact hcpt b hb⟩

theorem image_superlevelCompacts {A : Set X} (r : C(X, ℝ)) (hrA : ∀ x, x ∈ A ↔ r x = 0)
    (hcpt : ∀ b : ℝ, 0 < b → IsCompact {x | b ≤ r x}) (b : ℝ) (hb : 0 < b) :
    ((⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) ''
      (superlevelCompacts r hrA hcpt b hb : Set (Aᶜ : Set X))) = {x | b ≤ r x} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨⟨x, fun hxA => ?_⟩, hx, rfl⟩
    have h0 := (hrA x).mp hxA
    change b ≤ r x at hx
    linarith

private theorem mapsTo_boundary_superlevel {A : Set X} (r : C(X, ℝ))
    (hrA : ∀ x, x ∈ A ↔ r x = 0) (hcpt : ∀ b : ℝ, 0 < b → IsCompact {x | b ≤ r x}) (b : ℝ)
    (hb : 0 < b) :
    MapsTo (ContinuousMap.id X) A ((⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) ''
      (superlevelCompacts r hrA hcpt b hb : Set (Aᶜ : Set X)))ᶜ := by
  intro x hx hxK
  rw [image_superlevelCompacts] at hxK
  change b ≤ r x at hxK
  rw [(hrA x).mp hx] at hxK
  linarith

private theorem sublevel_eq_compl_image {A : Set X} (r : C(X, ℝ)) (hrA : ∀ x, x ∈ A ↔ r x = 0)
    (hcpt : ∀ b : ℝ, 0 < b → IsCompact {x | b ≤ r x}) (b : ℝ) (hb : 0 < b) :
    {x | r x < b} = ((⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) ''
      (superlevelCompacts r hrA hcpt b hb : Set (Aᶜ : Set X)))ᶜ := by
  rw [image_superlevelCompacts]
  ext x
  simp only [Set.mem_ofPred_eq, mem_compl_iff, not_le]

private theorem bijective_boundary_superlevel {A : Set X} (n : ℕ) (r : C(X, ℝ))
    (hrA : ∀ x, x ∈ A ↔ r x = 0) (hcpt : ∀ b : ℝ, 0 < b → IsCompact {x | b ≤ r x}) (b : ℝ)
    (hb : 0 < b) (hiso : Function.Bijective
      (integralRelativeHomologyMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) A {x | r x < b} from fun x hx => by
          change r x < b
          rw [(hrA x).mp hx]
          exact hb))) :
    Function.Bijective (integralRelativeHomologyMap n (ContinuousMap.id X)
      (mapsTo_boundary_superlevel r hrA hcpt b hb)) := by
  have key : ∀ (T : Set X) (_hT : {x | r x < b} = T) (h : MapsTo (ContinuousMap.id X) A T),
      Function.Bijective (integralRelativeHomologyMap n (ContinuousMap.id X) h) := by
    rintro T rfl h
    exact hiso
  exact key _ (sublevel_eq_compl_image r hrA hcpt b hb) _

private theorem mapsTo_image_compl {A : Set X} (K : Compacts (Aᶜ : Set X)) :
    MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) (K : Set (Aᶜ : Set X))ᶜ
      ((⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) '' (K : Set (Aᶜ : Set X)))ᶜ :=
  mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective)

private theorem superlevelCompacts_antitone {A : Set X} (r : C(X, ℝ))
    (hrA : ∀ x, x ∈ A ↔ r x = 0) (hcpt : ∀ b : ℝ, 0 < b → IsCompact {x | b ≤ r x}) {b b' : ℝ}
    (hb : 0 < b) (hb' : 0 < b') (hbb' : b ≤ b') :
    superlevelCompacts r hrA hcpt b' hb' ≤ superlevelCompacts r hrA hcpt b hb :=
  fun _ hy => le_trans hbb' hy

private theorem mapsTo_compl_image_superlevel {A : Set X} (r : C(X, ℝ))
    (hrA : ∀ x, x ∈ A ↔ r x = 0) (hcpt : ∀ b : ℝ, 0 < b → IsCompact {x | b ≤ r x}) {b b' : ℝ}
    (hb : 0 < b) (hb' : 0 < b') (hbb' : b ≤ b') :
    MapsTo (ContinuousMap.id X)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) ''
        (superlevelCompacts r hrA hcpt b hb : Set (Aᶜ : Set X)))ᶜ
      ((⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) ''
        (superlevelCompacts r hrA hcpt b' hb' : Set (Aᶜ : Set X)))ᶜ := by
  intro x hx hx'
  exact hx (image_mono (superlevelCompacts_antitone r hrA hcpt hb hb' hbb') hx')

private theorem mapsTo_image_compl_superlevel {A : Set X} (r : C(X, ℝ))
    (hrA : ∀ x, x ∈ A ↔ r x = 0) (hcpt : ∀ b : ℝ, 0 < b → IsCompact {x | b ≤ r x}) {b b' : ℝ}
    (hb : 0 < b) (hb' : 0 < b') (hbb' : b ≤ b') :
    MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X))
      (superlevelCompacts r hrA hcpt b hb : Set (Aᶜ : Set X))ᶜ
      ((⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) ''
        (superlevelCompacts r hrA hcpt b' hb' : Set (Aᶜ : Set X)))ᶜ := by
  intro y hy hy'
  obtain ⟨z, hz, hzy⟩ := hy'
  have : z = y := Subtype.val_injective hzy
  exact hy (this ▸ superlevelCompacts_antitone r hrA hcpt hb hb' hbb' hz)

private theorem restrict_transport_superlevel {A : Set X} (n : ℕ) (r : C(X, ℝ))
    (hrA : ∀ x, x ∈ A ↔ r x = 0) (hcpt : ∀ b : ℝ, 0 < b → IsCompact {x | b ≤ r x}) {b b' : ℝ}
    (hb : 0 < b) (hb' : 0 < b') (hbb' : b ≤ b')
    (γ : integralRelativeHomology n (superlevelCompacts r hrA hcpt b hb : Set (Aᶜ : Set X))ᶜ) :
    integralRelativeHomologyMap n (ContinuousMap.id X)
        (mapsTo_compl_image_superlevel r hrA hcpt hb hb' hbb')
        (integralRelativeHomologyMap n _ (mapsTo_image_compl _) γ) =
      integralRelativeHomologyMap n _ (mapsTo_image_compl _)
        (integralRelativeHomologyMap n (ContinuousMap.id (Aᶜ : Set X))
          (show MapsTo (ContinuousMap.id (Aᶜ : Set X))
            (superlevelCompacts r hrA hcpt b hb : Set (Aᶜ : Set X))ᶜ
            (superlevelCompacts r hrA hcpt b' hb' : Set (Aᶜ : Set X))ᶜ from
              compl_subset_compl.mpr (superlevelCompacts_antitone r hrA hcpt hb hb' hbb')) γ) :=
  (integralRelativeHomologyMap_comp_apply_of_eq n
    (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) (ContinuousMap.id X)
    (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X))
    (mapsTo_image_compl _) (mapsTo_compl_image_superlevel r hrA hcpt hb hb' hbb')
    (mapsTo_image_compl_superlevel r hrA hcpt hb hb' hbb') rfl γ).trans
    (integralRelativeHomologyMap_comp_apply_of_eq n (ContinuousMap.id (Aᶜ : Set X))
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X))
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X))
      (compl_subset_compl.mpr (superlevelCompacts_antitone r hrA hcpt hb hb' hbb'))
      (mapsTo_image_compl _) (mapsTo_image_compl_superlevel r hrA hcpt hb hb' hbb') rfl γ).symm

private theorem boundary_superlevel_comp {A : Set X} (n : ℕ) (r : C(X, ℝ))
    (hrA : ∀ x, x ∈ A ↔ r x = 0) (hcpt : ∀ b : ℝ, 0 < b → IsCompact {x | b ≤ r x}) {b b' : ℝ}
    (hb : 0 < b) (hb' : 0 < b') (hbb' : b ≤ b') (α : integralRelativeHomology n A) :
    integralRelativeHomologyMap n (ContinuousMap.id X)
        (mapsTo_boundary_superlevel r hrA hcpt b' hb') α =
      integralRelativeHomologyMap n (ContinuousMap.id X)
        (mapsTo_compl_image_superlevel r hrA hcpt hb hb' hbb')
        (integralRelativeHomologyMap n (ContinuousMap.id X)
          (mapsTo_boundary_superlevel r hrA hcpt b hb) α) :=
  (integralRelativeHomologyMap_comp_apply_of_eq n (ContinuousMap.id X) (ContinuousMap.id X)
    (ContinuousMap.id X) (mapsTo_boundary_superlevel r hrA hcpt b hb)
    (mapsTo_compl_image_superlevel r hrA hcpt hb hb' hbb')
    (mapsTo_boundary_superlevel r hrA hcpt b' hb') rfl α).symm

private theorem superlevel_class_eq {A : Set X} (n : ℕ) (r : C(X, ℝ))
    (hrA : ∀ x, x ∈ A ↔ r x = 0) (hcpt : ∀ b : ℝ, 0 < b → IsCompact {x | b ≤ r x})
    {a : ℝ} (ha : 0 < a)
    (hΦ : ∀ (b : ℝ) (hb : 0 < b), b ≤ a → Function.Bijective
      (integralRelativeHomologyMap n (ContinuousMap.id X)
        (mapsTo_boundary_superlevel r hrA hcpt b hb)))
    (cU : ∀ K : Compacts (Aᶜ : Set X), integralRelativeHomology n (K : Set (Aᶜ : Set X))ᶜ)
    (hcoh : ∀ (K L : Compacts (Aᶜ : Set X)) (h : K ≤ L),
      integralRelativeHomologyMap n (ContinuousMap.id (Aᶜ : Set X))
        (show (L : Set (Aᶜ : Set X))ᶜ ⊆ (K : Set (Aᶜ : Set X))ᶜ from compl_subset_compl.mpr h)
        (cU L) = cU K)
    (α : integralRelativeHomology n A)
    (hα : integralRelativeHomologyMap n (ContinuousMap.id X)
        (mapsTo_boundary_superlevel r hrA hcpt a ha) α =
      integralRelativeHomologyMap n _ (mapsTo_image_compl _)
        (cU (superlevelCompacts r hrA hcpt a ha)))
    (b : ℝ) (hb : 0 < b) (hba : b ≤ a) :
    integralRelativeHomologyMap n (ContinuousMap.id X)
        (mapsTo_boundary_superlevel r hrA hcpt b hb) α =
      integralRelativeHomologyMap n _ (mapsTo_image_compl _)
        (cU (superlevelCompacts r hrA hcpt b hb)) := by
  obtain ⟨β, hβ⟩ := (hΦ b hb hba).2 (integralRelativeHomologyMap n _ (mapsTo_image_compl _)
    (cU (superlevelCompacts r hrA hcpt b hb)))
  have hβα : β = α := by
    apply (hΦ a ha le_rfl).1
    rw [hα, boundary_superlevel_comp n r hrA hcpt hb ha hba β, hβ,
      restrict_transport_superlevel n r hrA hcpt hb ha hba,
      hcoh _ _ (superlevelCompacts_antitone r hrA hcpt hb ha hba)]
  rw [← hβα, hβ]

theorem bijective_transport_point {A : Set X} [T2Space X] (hA : IsClosed A) (n : ℕ)
    (y : (Aᶜ : Set X)) :
    Function.Bijective (integralRelativeHomologyMap n
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X))
      (show MapsTo Subtype.val ({y}ᶜ : Set (Aᶜ : Set X)) ({y.val}ᶜ : Set X) from
        fun _z hz hzy => hz (Subtype.ext (mem_singleton_iff.mp hzy)))) := by
  have hι : Topology.IsOpenEmbedding
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) :=
    hA.isOpen_compl.isOpenEmbedding_subtypeVal
  have hset : ((⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) ''
      ((({y} : Compacts (Aᶜ : Set X)) : Set (Aᶜ : Set X))))ᶜ = ({y.val}ᶜ : Set X) := by
    rw [show ((({y} : Compacts (Aᶜ : Set X))) : Set (Aᶜ : Set X)) = {y} from rfl,
      image_singleton]
    rfl
  have key : ∀ (T : Set X) (_hT : ((⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) ''
      ((({y} : Compacts (Aᶜ : Set X)) : Set (Aᶜ : Set X))))ᶜ = T)
      (h : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X))
        ({y}ᶜ : Set (Aᶜ : Set X)) T),
      Function.Bijective (integralRelativeHomologyMap n
        (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) h) := by
    rintro T rfl h
    exact integralRelativeHomologyMap_bijective_of_isOpenEmbedding n _ hι {y}
  exact key _ hset _

private theorem local_image_of_superlevel {A : Set X} (n : ℕ) (r : C(X, ℝ))
    (hrA : ∀ x, x ∈ A ↔ r x = 0) (hcpt : ∀ b : ℝ, 0 < b → IsCompact {x | b ≤ r x})
    (cU : ∀ K : Compacts (Aᶜ : Set X), integralRelativeHomology n (K : Set (Aᶜ : Set X))ᶜ)
    (μ : ∀ x : (Aᶜ : Set X), integralLocalHomology n x)
    (hcμ : ∀ (K : Compacts (Aᶜ : Set X)) (x : (Aᶜ : Set X)) (hx : x ∈ K),
      integralRelativeHomologyMap n (ContinuousMap.id (Aᶜ : Set X))
        (show (K : Set (Aᶜ : Set X))ᶜ ⊆ ({x}ᶜ : Set (Aᶜ : Set X)) from
          compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) (cU K) = μ x)
    (α : integralRelativeHomology n A) (x : (Aᶜ : Set X)) (b : ℝ) (hb : 0 < b)
    (hxb : b ≤ r x)
    (hα : integralRelativeHomologyMap n (ContinuousMap.id X)
        (mapsTo_boundary_superlevel r hrA hcpt b hb) α =
      integralRelativeHomologyMap n _ (mapsTo_image_compl _)
        (cU (superlevelCompacts r hrA hcpt b hb))) :
    integralRelativeHomologyMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) A ({x.val}ᶜ : Set X) from
          fun _y hy hyx => x.property ((mem_singleton_iff.mp hyx) ▸ hy)) α =
      integralRelativeHomologyMap n
        (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X))
        (show MapsTo Subtype.val ({x}ᶜ : Set (Aᶜ : Set X)) ({x.val}ᶜ : Set X) from
          fun _y hy hyx => hy (Subtype.ext (mem_singleton_iff.mp hyx))) (μ x) := by
  have hxK : x ∈ superlevelCompacts r hrA hcpt b hb := hxb
  have hX : MapsTo (ContinuousMap.id X)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) ''
        (superlevelCompacts r hrA hcpt b hb : Set (Aᶜ : Set X)))ᶜ ({x.val}ᶜ : Set X) :=
    fun z hz hzx => hz ⟨x, hxK, (mem_singleton_iff.mp hzx).symm⟩
  have hιK : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X))
      (superlevelCompacts r hrA hcpt b hb : Set (Aᶜ : Set X))ᶜ ({x.val}ᶜ : Set X) := by
    intro z hz hzx
    have : z = x := Subtype.ext (mem_singleton_iff.mp hzx)
    exact hz (this ▸ hxK)
  have hU : MapsTo (ContinuousMap.id (Aᶜ : Set X))
      (superlevelCompacts r hrA hcpt b hb : Set (Aᶜ : Set X))ᶜ ({x}ᶜ : Set (Aᶜ : Set X)) :=
    compl_subset_compl.mpr (singleton_subset_iff.mpr hxK)
  rw [← integralRelativeHomologyMap_comp_apply_of_eq n (ContinuousMap.id X) (ContinuousMap.id X)
    (ContinuousMap.id X) (mapsTo_boundary_superlevel r hrA hcpt b hb) hX _ rfl α, hα,
    integralRelativeHomologyMap_comp_apply_of_eq n
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) (ContinuousMap.id X)
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) (mapsTo_image_compl _) hX hιK rfl,
    ← integralRelativeHomologyMap_comp_apply_of_eq n (ContinuousMap.id (Aᶜ : Set X))
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X))
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) hU _ hιK rfl,
    hcμ _ x hxK]

private theorem superlevel_class_of_local {A : Set X} [T2Space X] [ChartedSpace E (Aᶜ : Set X)]
    (n : ℕ) (hn : Module.finrank ℝ E ≤ n) (r : C(X, ℝ)) (hA : IsClosed A)
    (hrA : ∀ x, x ∈ A ↔ r x = 0) (hcpt : ∀ b : ℝ, 0 < b → IsCompact {x | b ≤ r x})
    (cU : ∀ K : Compacts (Aᶜ : Set X), integralRelativeHomology n (K : Set (Aᶜ : Set X))ᶜ)
    (μ : ∀ x : (Aᶜ : Set X), integralLocalHomology n x)
    (hcμ : ∀ (K : Compacts (Aᶜ : Set X)) (x : (Aᶜ : Set X)) (hx : x ∈ K),
      integralRelativeHomologyMap n (ContinuousMap.id (Aᶜ : Set X))
        (show (K : Set (Aᶜ : Set X))ᶜ ⊆ ({x}ᶜ : Set (Aᶜ : Set X)) from
          compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) (cU K) = μ x)
    (α' : integralRelativeHomology n A)
    (hα' : ∀ x : (Aᶜ : Set X), integralRelativeHomologyMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) A ({x.val}ᶜ : Set X) from
          fun _y hy hyx => x.property ((mem_singleton_iff.mp hyx) ▸ hy)) α' =
      integralRelativeHomologyMap n
        (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X))
        (show MapsTo Subtype.val ({x}ᶜ : Set (Aᶜ : Set X)) ({x.val}ᶜ : Set X) from
          fun _y hy hyx => hy (Subtype.ext (mem_singleton_iff.mp hyx))) (μ x))
    (b : ℝ) (hb : 0 < b) :
    integralRelativeHomologyMap n (ContinuousMap.id X)
        (mapsTo_boundary_superlevel r hrA hcpt b hb) α' =
      integralRelativeHomologyMap n _ (mapsTo_image_compl _)
        (cU (superlevelCompacts r hrA hcpt b hb)) := by
  have hι : Topology.IsOpenEmbedding
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) :=
    hA.isOpen_compl.isOpenEmbedding_subtypeVal
  obtain ⟨γ, hγ⟩ := (integralRelativeHomologyMap_bijective_of_isOpenEmbedding n _ hι
    (superlevelCompacts r hrA hcpt b hb)).2
    (integralRelativeHomologyMap n (ContinuousMap.id X)
      (mapsTo_boundary_superlevel r hrA hcpt b hb) α')
  have hloc : γ = cU (superlevelCompacts r hrA hcpt b hb) := by
    apply integralRelativeHomology_eq_of_local_restrictions (E := E) n hn _
      (superlevelCompacts r hrA hcpt b hb).isCompact
    intro y hy
    rw [hcμ _ y hy]
    apply (bijective_transport_point hA n y).1
    have hX : MapsTo (ContinuousMap.id X)
        ((⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) ''
          (superlevelCompacts r hrA hcpt b hb : Set (Aᶜ : Set X)))ᶜ ({y.val}ᶜ : Set X) :=
      fun z hz hzy => hz ⟨y, hy, (mem_singleton_iff.mp hzy).symm⟩
    have hιK : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X))
        (superlevelCompacts r hrA hcpt b hb : Set (Aᶜ : Set X))ᶜ ({y.val}ᶜ : Set X) := by
      intro z hz hzy
      have : z = y := Subtype.ext (mem_singleton_iff.mp hzy)
      exact hz (this ▸ hy)
    rw [integralRelativeHomologyMap_comp_apply_of_eq n (ContinuousMap.id (Aᶜ : Set X))
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X))
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X))
      (compl_subset_compl.mpr (singleton_subset_iff.mpr hy))
      (show MapsTo Subtype.val ({y}ᶜ : Set (Aᶜ : Set X)) ({y.val}ᶜ : Set X) from
        fun _z hz hzy => hz (Subtype.ext (mem_singleton_iff.mp hzy))) hιK rfl,
      ← integralRelativeHomologyMap_comp_apply_of_eq n
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) (ContinuousMap.id X)
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X))
      (mapsTo_iff_image_subset.mpr (image_compl_subset hι.injective)) hX hιK rfl, hγ,
      integralRelativeHomologyMap_comp_apply_of_eq n (ContinuousMap.id X) (ContinuousMap.id X)
      (ContinuousMap.id X) (mapsTo_boundary_superlevel r hrA hcpt b hb) hX
      (show MapsTo (ContinuousMap.id X) A ({y.val}ᶜ : Set X) from
        fun _z hz hzy => y.property ((mem_singleton_iff.mp hzy) ▸ hz)) rfl]
    exact hα' y
  rw [← hγ, hloc]

/-- **Relative fundamental class from an orientation of the interior.** Let `A ⊆ X` be closed
with complement charted on `E` (`dim E ≤ n`), and let `r ≥ 0` vanish exactly on `A`, have
compact superlevel sets `{b ≤ r}` for `b > 0`, and satisfy: `A ⊆ {r < b}` induces isomorphisms on
`Hₙ(X, -; ℤ)` for `0 < b ≤ a`. Then every locally realized family `μ` of local classes on
`X ∖ A` (an integral orientation of `X ∖ A`) is the family of local images of a unique class
in `Hₙ(X, A; ℤ)`. -/
theorem existsUnique_integralRelativeClass_of_locallyRealized [T2Space X]
    {A : Set X} [ChartedSpace E (Aᶜ : Set X)] (n : ℕ) (hn : Module.finrank ℝ E ≤ n)
    (r : C(X, ℝ)) (hrA : ∀ x, x ∈ A ↔ r x = 0) (hrn : ∀ x, 0 ≤ r x) {a : ℝ} (ha : 0 < a)
    (hcpt : ∀ b : ℝ, 0 < b → IsCompact {x | b ≤ r x})
    (hiso : ∀ (b : ℝ) (hb : 0 < b), b ≤ a → Function.Bijective
      (integralRelativeHomologyMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) A {x | r x < b} from fun x hx => by
          change r x < b
          rw [(hrA x).mp hx]
          exact hb)))
    (μ : ∀ x : (Aᶜ : Set X), integralLocalHomology n x)
    (hlocal : ∀ x : (Aᶜ : Set X), ∃ L : Set (Aᶜ : Set X), IsCompact L ∧ x ∈ interior L ∧
      ∃ c : integralRelativeHomology n Lᶜ, ∀ y (hy : y ∈ L),
        integralRelativeHomologyMap n (ContinuousMap.id (Aᶜ : Set X))
          (show Lᶜ ⊆ ({y}ᶜ : Set (Aᶜ : Set X)) from
            compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) c = μ y) :
    ∃! α : integralRelativeHomology n A, ∀ x : (Aᶜ : Set X),
      integralRelativeHomologyMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) A ({x.val}ᶜ : Set X) from
            fun _y hy hyx => x.property ((mem_singleton_iff.mp hyx) ▸ hy)) α =
        integralRelativeHomologyMap n
          (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X))
          (show MapsTo Subtype.val ({x}ᶜ : Set (Aᶜ : Set X)) ({x.val}ᶜ : Set X) from
            fun _y hy hyx => hy (Subtype.ext (mem_singleton_iff.mp hyx))) (μ x) := by
  have hA : IsClosed A := by
    have : A = r ⁻¹' {0} := Set.ext fun x => (hrA x).trans Iff.rfl
    rw [this]
    exact isClosed_singleton.preimage r.continuous
  obtain ⟨cU, ⟨hcoh, hcμ⟩, -⟩ :=
    exists_unique_compact_homology_family_of_locally_realized_family (E := E)
      (X := (Aᶜ : Set X)) n hn μ hlocal
  have hΦ : ∀ (b : ℝ) (hb : 0 < b), b ≤ a → Function.Bijective
      (integralRelativeHomologyMap n (ContinuousMap.id X)
        (mapsTo_boundary_superlevel r hrA hcpt b hb)) :=
    fun b hb hba => bijective_boundary_superlevel n r hrA hcpt b hb (hiso b hb hba)
  obtain ⟨α, hα⟩ := (hΦ a ha le_rfl).2 (integralRelativeHomologyMap n _ (mapsTo_image_compl _)
    (cU (superlevelCompacts r hrA hcpt a ha)))
  refine ⟨α, fun x => ?_, fun α' hα' => ?_⟩
  · have hrx : 0 < r x := by
      rcases (hrn x).lt_or_eq with h | h
      · exact h
      · exact (x.property ((hrA x).mpr h.symm)).elim
    have hb : 0 < min a (r x) := lt_min ha hrx
    exact local_image_of_superlevel n r hrA hcpt cU μ hcμ α x (min a (r x)) hb
      (min_le_right a (r x))
      (superlevel_class_eq n r hrA hcpt ha hΦ cU hcoh α hα (min a (r x)) hb (min_le_left a (r x)))
  · apply (hΦ a ha le_rfl).1
    rw [hα]
    exact superlevel_class_of_local (E := E) n hn r hA hrA hcpt cU μ hcμ α' hα' a ha

end RelativeFundamentalClass

end IndexTheory.Topology

namespace IndexTheory.Topology

open Set TopologicalSpace
open scoped Manifold ContDiff Topology

section InteriorOrientation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- The interior of a manifold with boundary, as the open complement of the boundary. -/
def interiorOpens : Opens M :=
  ⟨((𝓡∂ (n + 1)).boundary M)ᶜ,
    ((𝓡∂ (n + 1)).isClosed_boundary (n := ∞) (by simp)).isOpen_compl⟩

instance boundarylessManifold_interiorOpens :
    BoundarylessManifold (𝓡∂ (n + 1)) (interiorOpens (n := n) (M := M)) where
  isInteriorPoint' x := (𝓡∂ (n + 1)).isInteriorPoint_iff_isInteriorPoint_val.mpr (by
    have hx : x.val ∉ (𝓡∂ (n + 1)).boundary M := x.property
    rw [← ModelWithCorners.compl_interior] at hx
    exact not_not.mp hx)

/-- The model-vector-space atlas on the interior. -/
@[reducible]
def interiorOpensChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (interiorOpens (n := n) (M := M)) :=
  DifferentialGeometry.Manifold.interiorChartedSpace (𝓡∂ (n + 1)) ∞
    (M := interiorOpens (n := n) (M := M))

theorem extChartAt_interiorOpens_eventuallyEq (p x : interiorOpens (n := n) (M := M)) :
    (extChartAt (𝓡∂ (n + 1)) p ∘ (extChartAt (𝓡∂ (n + 1)) x).symm) =ᶠ[𝓝
      (extChartAt (𝓡∂ (n + 1)) x.val x.val)]
      (extChartAt (𝓡∂ (n + 1)) p.val ∘ (extChartAt (𝓡∂ (n + 1)) x.val).symm) := by
  have h1 := TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq
    (H := EuclideanHalfSpace (n + 1))
    (interiorOpens (n := n) (M := M)) (x := x)
  have h2 : Filter.Tendsto (𝓡∂ (n + 1)).symm (𝓝 (extChartAt (𝓡∂ (n + 1)) x.val x.val))
      (𝓝 (chartAt (EuclideanHalfSpace (n + 1)) x.val x.val)) := by
    have := (𝓡∂ (n + 1)).continuous_symm.tendsto (extChartAt (𝓡∂ (n + 1)) x.val x.val)
    rwa [show (𝓡∂ (n + 1)).symm (extChartAt (𝓡∂ (n + 1)) x.val x.val) =
      chartAt (EuclideanHalfSpace (n + 1)) x.val x.val from (𝓡∂ (n + 1)).left_inv _] at this
  filter_upwards [h2.eventually h1] with z hz
  simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, TopologicalSpace.Opens.chartAt_eq]
  rw [OpenPartialHomeomorph.subtypeRestr_coe]
  simp only [Set.domRestrict_apply, Function.comp_apply] at hz ⊢
  rw [hz]
  rfl

theorem isInteriorPoint_interiorOpens_val (x : interiorOpens (n := n) (M := M)) :
    (𝓡∂ (n + 1)).IsInteriorPoint x.val := by
  have hx : x.val ∉ (𝓡∂ (n + 1)).boundary M := x.property
  rw [← ModelWithCorners.compl_interior] at hx
  exact not_not.mp hx

/-- In the interior, the tangent trivializations of the model-space atlas agree with those of
the ambient boundary atlas. -/
theorem trivializationAt_interiorOpens_snd (p x : interiorOpens (n := n) (M := M))
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    let _ := interiorOpensChartedSpace (n := n) (M := M)
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1
        (interiorOpens (n := n) (M := M)) :=
      (DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ (n + 1)) ∞
        (M := interiorOpens (n := n) (M := M))).of_le (by simp)
    ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) p) ⟨x, v⟩).2 =
      ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) p.val)
        ⟨x.val, v⟩).2 := by
  intro _ _
  rw [TangentBundle.trivializationAt_apply, TangentBundle.trivializationAt_apply]
  change fderivWithin ℝ (extChartAt (𝓡∂ (n + 1)) p ∘ (extChartAt (𝓡∂ (n + 1)) x).symm)
      (range (id : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))))
      (extChartAt (𝓡∂ (n + 1)) x.val x.val) v =
    fderivWithin ℝ (extChartAt (𝓡∂ (n + 1)) p.val ∘ (extChartAt (𝓡∂ (n + 1)) x.val).symm)
      (range (𝓡∂ (n + 1))) (extChartAt (𝓡∂ (n + 1)) x.val x.val) v
  have hint := isInteriorPoint_interiorOpens_val x
  have hnhds : range (𝓡∂ (n + 1)) ∈ 𝓝 (extChartAt (𝓡∂ (n + 1)) x.val x.val) :=
    mem_interior_iff_mem_nhds.mp hint
  rw [range_id, fderivWithin_univ, fderivWithin_of_mem_nhds hnhds,
    (extChartAt_interiorOpens_eventuallyEq p x).fderiv_eq]

/-- Change the index type `Fin a` of an orientation along `a = b`. -/
def orientationCast {V : Type} [AddCommGroup V] [Module ℝ V] {a b : ℕ} (h : a = b)
    (o : Orientation ℝ V (Fin a)) : Orientation ℝ V (Fin b) := h ▸ o

theorem orientation_map_orientationCast {V W : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {a b : ℕ} (h : a = b) (f : V ≃ₗ[ℝ] W)
    (o : Orientation ℝ V (Fin a)) :
    Orientation.map (Fin b) f (orientationCast h o) = orientationCast h (Orientation.map (Fin a) f o) := by
  subst h
  rfl

/-- The tangent orientation of the interior (model-space atlas) induced by an orientation of the
manifold with boundary. -/
def interiorTangentOrientation (o : DifferentialGeometry.ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1))
    (x : interiorOpens (n := n) (M := M)) :
    Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) :=
  orientationCast o.dimension_eq.symm (o.orientation x.val)

open DifferentialGeometry in
/-- The induced tangent orientation of the interior is locally constant in the charts of the
model-space atlas. -/
theorem interiorTangentOrientation_locality
    (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)) :
    let _ := interiorOpensChartedSpace (n := n) (M := M)
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1
        (interiorOpens (n := n) (M := M)) :=
      (DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ (n + 1)) ∞
        (M := interiorOpens (n := n) (M := M))).of_le (by simp)
    ∀ p : interiorOpens (n := n) (M := M), ∃ (V : Set (interiorOpens (n := n) (M := M)))
      (hVs : V ⊆ (chartAt (EuclideanSpace ℝ (Fin (n + 1))) p).source),
      IsOpen V ∧ p ∈ V ∧ ∀ (x : interiorOpens (n := n) (M := M)) (hx : x ∈ V),
        (Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))))
          ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
            (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using
              (hVs hx))).toLinearEquiv
          (interiorTangentOrientation o x)) =
          (Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))))
          ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
            (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) p).continuousLinearEquivAt ℝ p
            (by simpa only [TangentBundle.trivializationAt_baseSet] using
              (mem_chart_source (EuclideanSpace ℝ (Fin (n + 1))) p))).toLinearEquiv
          (interiorTangentOrientation o p)) := by
  intro _ _ p
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let U := interiorOpens (n := n) (M := M)
  have hp : p.val ∈ (trivializationAt E (TangentSpace (𝓡∂ (n + 1))) p.val).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_chart_source _ _
  obtain ⟨W, hWo, hpW, hWs, hW⟩ := o.locally_constant p.val p.val hp
  refine ⟨Subtype.val ⁻¹' W ∩ (chartAt E p).source, inter_subset_right,
    (hWo.preimage continuous_subtype_val).inter (chartAt E p).open_source,
    ⟨hpW, mem_chart_source E p⟩, fun x hx => ?_⟩
  have heq : ∀ (y : U) (hy : y ∈ (chartAt E p).source) (hy' : y.val ∈
      (trivializationAt E (TangentSpace (𝓡∂ (n + 1))) p.val).baseSet),
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ y
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hy)).toLinearEquiv =
      tangentChartEquiv (𝓡∂ (n + 1)) M p.val y.val hy' := by
    intro y hy hy'
    apply LinearEquiv.ext
    intro v
    exact trivializationAt_interiorOpens_snd p y v
  simp only [interiorTangentOrientation]
  erw [orientation_map_orientationCast, orientation_map_orientationCast,
    heq x hx.2 (hWs hx.1), heq p (mem_chart_source E p) hp, hW x.val hx.1]
  rfl

open DifferentialGeometry DifferentialGeometry.Topology Classical in
/-- **Integral relative fundamental class of an oriented compact manifold with boundary.**
For an orientation `o` and a generator `c` of `H_N(E, E ∖ 0; ℤ)` there is a family `μ` of
local generators on the interior, determined by the chart orientations of `o` (the family is
`c` or `-c` in normalized chart coordinates according to whether the chart preserves the
orientation), and a unique class in `H_N(M, ∂M; ℤ)` whose local images are `μ`. -/
theorem existsUnique_integralRelativeFundamentalClass [T2Space M] [CompactSpace M]
    (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1))
    (c : integralLocalHomology (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
      (0 : EuclideanSpace ℝ (Fin (n + 1))))
    (hc : Function.Bijective (fun k : ℤ => k • c)) :
    let _ := interiorOpensChartedSpace (n := n) (M := M)
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1
        (interiorOpens (n := n) (M := M)) :=
      (DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ (n + 1)) ∞
        (M := interiorOpens (n := n) (M := M))).of_le (by simp)
    ∃ μ : ∀ x : interiorOpens (n := n) (M := M),
        integralLocalHomology (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) x,
      (∀ (p x : interiorOpens (n := n) (M := M))
          (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin (n + 1))) p).source),
        ((integralRelativeHomologyMap (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
          (toContinuousMap (Homeomorph.subRight (chartAt (EuclideanSpace ℝ (Fin (n + 1))) p x)))
          (show MapsTo (Homeomorph.subRight (chartAt (EuclideanSpace ℝ (Fin (n + 1))) p x))
            ({chartAt (EuclideanSpace ℝ (Fin (n + 1))) p x}ᶜ :
              Set (EuclideanSpace ℝ (Fin (n + 1))))
            ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) from
              fun _ hz => sub_ne_zero.mpr hz)).comp
          (integralLocalHomologyOpenPartialHomeomorphIso
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
            (chartAt (EuclideanSpace ℝ (Fin (n + 1))) p) x hx).hom.hom) (μ x) =
          if (Orientation.map _
            ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
              (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) p).continuousLinearEquivAt ℝ x
              (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toLinearEquiv
            (interiorTangentOrientation o x)) =
              (Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))).orientation then c else -c) ∧
      (∀ x, Function.Bijective (fun z : ℤ => z • μ x)) ∧
      ∃! α : integralRelativeHomology (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
          ((𝓡∂ (n + 1)).boundary M),
        ∀ x : interiorOpens (n := n) (M := M),
          integralRelativeHomologyMap (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
              (ContinuousMap.id M)
              (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({x.val}ᶜ : Set M) from
                fun _y hy hyx => x.property ((mem_singleton_iff.mp hyx) ▸ hy)) α =
            integralRelativeHomologyMap (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
              (⟨Subtype.val, continuous_subtype_val⟩ : C(interiorOpens (n := n) (M := M), M))
              (show MapsTo Subtype.val ({x}ᶜ : Set (interiorOpens (n := n) (M := M)))
                ({x.val}ᶜ : Set M) from
                fun _y hy hyx => hy (Subtype.ext (mem_singleton_iff.mp hyx))) (μ x) := by
  intro _ _
  let E := EuclideanSpace ℝ (Fin (n + 1))
  obtain ⟨μ, ⟨hmaps, hreal⟩, -⟩ :=
    exists_locally_realized_family_of_tangent_orientation_locality
      (interiorTangentOrientation o) (Module.finBasis ℝ E).orientation c
      (interiorTangentOrientation_locality o)
  have hgen : ∀ x, Function.Bijective (fun z : ℤ => z • μ x) := fun x =>
    integralLocalHomology_generator_of_orientation_coordinates x x (mem_chart_source E x)
      (interiorTangentOrientation o x) (Module.finBasis ℝ E).orientation c hc (μ x)
      (hmaps x x (mem_chart_source E x))
  obtain ⟨r, hrn, hrzero, a, ha, hcol⟩ :=
    IndexTheory.Topology.exists_definingFunction_boundary_relativeHomology (n := n) (M := M)
  have hrA : ∀ x, x ∈ (𝓡∂ (n + 1)).boundary M ↔ r x = 0 := fun x => (hrzero x).symm
  have hcpt : ∀ b : ℝ, 0 < b → IsCompact {x | b ≤ r x} :=
    fun b _ => (isClosed_le continuous_const r.continuous).isCompact
  refine ⟨μ, hmaps, hgen, ?_⟩
  let _ : ChartedSpace E (((𝓡∂ (n + 1)).boundary M)ᶜ : Set M) :=
    interiorOpensChartedSpace (n := n) (M := M)
  exact existsUnique_integralRelativeClass_of_locallyRealized (E := E) (X := M)
    (A := (𝓡∂ (n + 1)).boundary M) (Module.finrank ℝ E) le_rfl r hrA hrn ha hcpt
    (fun b hb hba => (hcol b hb hba (fun x hx => by
      change r x < b
      rw [(hrA x).mp hx]
      exact hb) integralSingularCoefficients (Module.finrank ℝ E)).1) μ hreal

end InteriorOrientation

end IndexTheory.Topology

namespace IndexTheory.DeRham

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry.Topology
open scoped Simplicial

section FundamentalCycle

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The integral-to-real chain map is natural for continuous maps. -/
theorem intChainToReal_map (j : ℕ) (f : C(X, Y)) (c : (integralSingularChains X).X j) :
    intChainToReal j ((integralSingularChainMap f).f j c) =
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f j (intChainToReal j c) := by
  obtain ⟨p, rfl⟩ := (integralSingularChainRepr j X).symm.surjective c
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single σ z =>
    rw [show (integralSingularChainRepr j X).symm (Finsupp.single σ z) =
        z • integralSimplexChain j σ by
      rw [LinearEquiv.symm_apply_eq, map_zsmul, integralSingularChainRepr_simplex,
        Finsupp.smul_single, smul_eq_mul, mul_one]]
    rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, integralSimplexChain_map,
      intChainToReal_simplex, intChainToReal_simplex]
    have h := SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of X))
      (TopCat.toSSet.obj (TopCat.of Y)) (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of ℝ (ULift.{0} ℝ)) σ
    have h2 := congrArg (fun F => F (ULift.up (1 : ℝ))) h
    exact congrArg (z • ·) h2.symm

private theorem integralRelativeChainSequence_eval_shortExact (A : Set X) (j : ℕ) :
    ((integralRelativeChainSequence A).map
      (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) j)).ShortExact :=
  (integralRelativeChainSequence_shortExact A).map_of_exact _

open DifferentialGeometry.Topology.SingularPair in
/-- Every integral relative class has an absolute integral representative whose real image is a
real relative cycle of the singular simplicial pair. -/
theorem exists_integralRelativeCycle_rep (A : Set X) (j : ℕ)
    (α : integralRelativeHomology (j + 1) A) :
    ∃ (c : (integralSingularChains X).X (j + 1))
      (hc : (integralRelativeChainSequence A).g.f (j + 1) c ∈
        LinearMap.ker ((integralRelativeChains A).sc (j + 1)).g.hom),
      moduleHomologyClass ((integralRelativeChains A).sc (j + 1)) ⟨_, hc⟩ = α ∧
      ((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
          (intChainToReal (j + 1) c) ∈
        complexCycles ((pair (TopCat.of X) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ)))
          (j + 1) := by
  obtain ⟨z, rfl⟩ := moduleHomologyClass_surjective _ α
  have hepi := (integralRelativeChainSequence_eval_shortExact A (j + 1)).epi_g
  obtain ⟨c₀, hcz₀⟩ := (ModuleCat.epi_iff_surjective _).mp hepi z.val
  let c : (integralSingularChains X).X (j + 1) := c₀
  have hcz : (integralRelativeChainSequence A).g.f (j + 1) c = z.val := hcz₀
  have hc : (integralRelativeChainSequence A).g.f (j + 1) c ∈
      LinearMap.ker ((integralRelativeChains A).sc (j + 1)).g.hom := hcz ▸ z.property
  refine ⟨c, hc, congrArg _ (Subtype.ext hcz), ?_⟩
  rw [mem_complexCycles_succ]
  have hz0 : ((integralRelativeChains A).d (j + 1) j).hom
      ((integralRelativeChainSequence A).g.f (j + 1) c) = 0 := by
    have h : ((integralRelativeChains A).sc (j + 1)).g.hom
        ((integralRelativeChainSequence A).g.f (j + 1) c) = 0 := hc
    change ((integralRelativeChains A).d (j + 1) ((ComplexShape.down ℕ).next (j + 1))).hom
      ((integralRelativeChainSequence A).g.f (j + 1) c) = 0 at h
    rw [ChainComplex.next_nat_succ] at h
    exact h
  have hgd : (integralRelativeChainSequence A).g.f j
      ((integralSingularChains X).d (j + 1) j c) = 0 := by
    exact (congrArg (fun F => F c) (congrArg ModuleCat.Hom.hom
      ((integralRelativeChainSequence A).g.comm (j + 1) j))).symm.trans hz0
  obtain ⟨a₀, ha₀⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (integralRelativeChainSequence_eval_shortExact A j).exact
    ((integralSingularChains X).d (j + 1) j c) hgd
  let a : (integralSingularChains (A : Set X)).X j := a₀
  have ha : (integralSingularChainMap (singularSubspaceInclusion A)).f j a =
      (integralSingularChains X).d (j + 1) j c := ha₀
  have hπd := congrArg (fun F => F (intChainToReal (j + 1) c)) (congrArg ModuleCat.Hom.hom
    (((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).comm (j + 1) j))
  change ((pair (TopCat.of X) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))).d (j + 1) j
      (((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
        (intChainToReal (j + 1) c)) =
    ((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f j
      ((ssetChains (TopCat.toSSet.obj (TopCat.of X))).d (j + 1) j (intChainToReal (j + 1) c))
    at hπd
  change ((pair (TopCat.of X) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))).d (j + 1) j
      (((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
        (intChainToReal (j + 1) c)) = 0
  rw [hπd, intChainToReal_d, ← ha, intChainToReal_map]
  exact congrArg (fun F => F (intChainToReal j a)) (congrArg ModuleCat.Hom.hom
    ((pair (TopCat.of X) A).chainComplex_condition_f (ModuleCat.of ℝ (ULift.{0} ℝ)) j))

end FundamentalCycle

end IndexTheory.DeRham

namespace IndexTheory.DeRham

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry.Topology DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff

/-- **Signature form of a compact oriented four-manifold with boundary.** For a compact smooth
oriented four-manifold `M` with boundary there is an integral relative fundamental cycle `c` of
`(M, ∂M)` (its class generates the local homology at every interior point; it exists by the
orientation), and for the real class `[M, ∂M]` of `c` the cup pairing on
`range (H²(M, ∂M; ℝ) → H²(M; ℝ))` evaluated on `[M, ∂M]` is a symmetric nondegenerate form on a
finite-dimensional space. -/
theorem boundaryImageCupPairing_two_nondegenerate_of_orientation
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [CompactSpace M]
    (o : DifferentialGeometry.ManifoldOrientation (𝓡∂ 4) M 4) :
    ∃ (c : (integralSingularChains M).X 4)
      (hc : (integralRelativeChainSequence ((𝓡∂ 4).boundary M)).g.f 4 c ∈
        LinearMap.ker ((integralRelativeChains ((𝓡∂ 4).boundary M)).sc 4).g.hom)
      (hcℝ : ((pair (TopCat.of M) ((𝓡∂ 4).boundary M)).chainComplexπ
          (ModuleCat.of ℝ (ULift.{0} ℝ))).f 4 (intChainToReal 4 c) ∈
        complexCycles ((pair (TopCat.of M) ((𝓡∂ 4).boundary M)).chainComplex
          (ModuleCat.of ℝ (ULift.{0} ℝ))) 4),
      (∀ (p : M) (hp : p ∉ (𝓡∂ 4).boundary M), Function.Bijective (fun z : ℤ => z •
        integralRelativeHomologyMap 4 (ContinuousMap.id M)
          (show Set.MapsTo (ContinuousMap.id M) ((𝓡∂ 4).boundary M) ({p}ᶜ : Set M) from
            fun _x hx hxp => hp ((Set.mem_singleton_iff.mp hxp) ▸ hx))
          (moduleHomologyClass ((integralRelativeChains ((𝓡∂ 4).boundary M)).sc 4) ⟨_, hc⟩))) ∧
      FiniteDimensional ℝ
          (ssetRelativeToAbsoluteCohomology (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2).range ∧
        (ssetImageCupPairing (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2
          (complexCycleClass _ 4 ⟨_, hcℝ⟩)).IsSymm ∧
        (ssetImageCupPairing (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2
          (complexCycleClass _ 4 ⟨_, hcℝ⟩)).Nondegenerate := by
  let E := EuclideanSpace ℝ (Fin 4)
  let A := (𝓡∂ 4).boundary M
  have hA : IsClosed A := (𝓡∂ 4).isClosed_boundary (n := ∞) (by simp)
  obtain ⟨c0, hc0⟩ := exists_integralLocalHomology_generator (0 : E)
  have h := IndexTheory.Topology.existsUnique_integralRelativeFundamentalClass (n := 3) o c0 hc0
  obtain ⟨μ, -, hgen, α, hα, -⟩ := h
  have key : ∀ (N : ℕ) (_hN : N = 4)
      (μ : ∀ x : IndexTheory.Topology.interiorOpens (n := 3) (M := M), integralLocalHomology N x)
      (_hgen : ∀ x, Function.Bijective (fun z : ℤ => z • μ x))
      (α : integralRelativeHomology N A)
      (_hα : ∀ x : IndexTheory.Topology.interiorOpens (n := 3) (M := M),
        integralRelativeHomologyMap N (ContinuousMap.id M)
            (show MapsTo (ContinuousMap.id M) A ({x.val}ᶜ : Set M) from
              fun _y hy hyx => x.property ((mem_singleton_iff.mp hyx) ▸ hy)) α =
          integralRelativeHomologyMap N
            (⟨Subtype.val, continuous_subtype_val⟩ :
              C(IndexTheory.Topology.interiorOpens (n := 3) (M := M), M))
            (show MapsTo Subtype.val ({x}ᶜ : Set (IndexTheory.Topology.interiorOpens (n := 3)
              (M := M))) ({x.val}ᶜ : Set M) from
              fun _y hy hyx => hy (Subtype.ext (mem_singleton_iff.mp hyx))) (μ x)),
      ∃ β : integralRelativeHomology 4 A, ∀ (p : M) (hp : p ∉ A),
        Function.Bijective (fun z : ℤ => z • integralRelativeHomologyMap 4 (ContinuousMap.id M)
          (show Set.MapsTo (ContinuousMap.id M) A ({p}ᶜ : Set M) from
            fun _x hx hxp => hp ((Set.mem_singleton_iff.mp hxp) ▸ hx)) β) := by
    rintro N rfl μ hgen α hα
    refine ⟨α, fun p hp => ?_⟩
    let x : IndexTheory.Topology.interiorOpens (n := 3) (M := M) := ⟨p, hp⟩
    have hx := hα x
    have hT := IndexTheory.Topology.bijective_transport_point hA 4 x
    change Function.Bijective (fun z : ℤ => z • integralRelativeHomologyMap 4
      (ContinuousMap.id M) _ α)
    simp only [hx]
    have hcomp : (fun z : ℤ => z • integralRelativeHomologyMap 4
        (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set M), M))
        (show MapsTo Subtype.val ({x}ᶜ : Set (Aᶜ : Set M)) ({x.val}ᶜ : Set M) from
          fun _y hy hyx => hy (Subtype.ext (mem_singleton_iff.mp hyx))) (μ x)) =
        (integralRelativeHomologyMap 4
          (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set M), M))
          (show MapsTo Subtype.val ({x}ᶜ : Set (Aᶜ : Set M)) ({x.val}ᶜ : Set M) from
            fun _y hy hyx => hy (Subtype.ext (mem_singleton_iff.mp hyx)))) ∘
          (fun z : ℤ => z • μ x) := by
      funext z
      exact (map_zsmul _ z (μ x)).symm
    erw [hcomp]
    exact hT.comp (hgen x)
  obtain ⟨β, hβ⟩ := key _ finrank_euclideanSpace_fin μ hgen α hα
  obtain ⟨c, hc, hclass, hcℝ⟩ := exists_integralRelativeCycle_rep A 3 β
  have hgen' : ∀ (p : M) (hp : p ∉ A), Function.Bijective (fun z : ℤ => z •
      integralRelativeHomologyMap 4 (ContinuousMap.id M)
        (show Set.MapsTo (ContinuousMap.id M) A ({p}ᶜ : Set M) from
          fun _x hx hxp => hp ((Set.mem_singleton_iff.mp hxp) ▸ hx))
        (moduleHomologyClass ((integralRelativeChains A).sc 4) ⟨_, hc⟩)) := by
    intro p hp
    rw [hclass]
    exact hβ p hp
  exact ⟨c, hc, hcℝ, hgen',
    boundaryImageCupPairing_two_nondegenerate_of_fundamentalCycle c hc hcℝ hgen'⟩

end IndexTheory.DeRham
