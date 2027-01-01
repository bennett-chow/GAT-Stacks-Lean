/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCocycleSupport

/-! # Cup products of opposite-side classes vanish on an open cover

The proof uses actual relative cocycles, the Alexander--Whitney front/back formula,
and the singular small-chain homotopy equivalence. It applies over every commutative ring.
-/

public section
noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite Simplicial MonoidalCategory
open scoped ContinuousMap

namespace Smoothability

variable (k : Type) [CommRing k] {X : Type} [TopologicalSpace X]

/-- The original ordinary cup product, with the unit coefficient pairing. -/
@[expose] def singularModuleCup (p q n : ℕ) (h : p + q = n) :
    singularModuleCohomology k p X →ₗ[k] singularModuleCohomology k q X →ₗ[k]
      singularModuleCohomology k n X :=
  (TopCat.of X).singularCup (R := ModuleCat.of k k) (S := ModuleCat.of k k)
    (T := ModuleCat.of k k) (M := ModuleCat.of k k) (N := ModuleCat.of k k)
    (P := ModuleCat.of k k) k (λ_ (ModuleCat.of k k)).inv
    (λ_ (ModuleCat.of k k)).hom p q n h

/-- The actual two-set cover indexed by a Boolean. -/
@[expose] def moduleTwoSetCover (U V : Set X) (b : Bool) : Set X :=
  if b then V else U

/-- The cup cochain is zero on small chains when its two factors vanish on opposite pieces. -/
theorem singularCupCochain_small_eq_zero (U V : Set X) (p q n : ℕ) (h : p + q = n)
    (φ : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).X p ⟶
      ModuleCat.of k k)
    (ψ : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).X q ⟶
      ModuleCat.of k k)
    (hφ : (SSet.chainComplexMap
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) (ModuleCat.of k k)).f p ≫
        φ = 0)
    (hψ : (SSet.chainComplexMap
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U))) (ModuleCat.of k k)).f q ≫
        ψ = 0) :
    (SSet.chainComplexMap ((TopCat.of X).smallSingularSubcomplex (moduleTwoSetCover U V)).ι
      (ModuleCat.of k k)).f n ≫
      TauCeti.ChainComplex.cupCochain k
        ((TopCat.of X).alexanderWhitneyDiagonal (λ_ (ModuleCat.of k k)).inv)
        (λ_ (ModuleCat.of k k)).hom p q n h φ ψ = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [SSet.ι_chainComplexMap_f_assoc,
    TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal]
  have hσ : (((TopCat.of X).smallSingularSubcomplex (moduleTwoSetCover U V)).ι.app
      (op ⦋n⦌)) σ = σ.1 := rfl
  rw [hσ]
  obtain ⟨b, hb⟩ := (TopCat.mem_smallSingularSubcomplex_iff
    (TopCat.of X) (moduleTwoSetCover U V) σ.1).mp σ.property
  cases b
  · have hz := singularCochain_simplex_eq_zero_of_restriction k q U ψ hψ
      ((TopCat.toSSet.obj (TopCat.of X)).map (SimplexCategory.subinterval p q (by omega)).op σ.1)
      (singularSimplex_face_range_subset U σ.1 hb _)
    simp only [hz, MonoidalPreadditive.tensor_zero, comp_zero, zero_comp]
  · have hz := singularCochain_simplex_eq_zero_of_restriction k p V φ hφ
      ((TopCat.toSSet.obj (TopCat.of X)).map (SimplexCategory.subinterval 0 p (by omega)).op σ.1)
      (singularSimplex_face_range_subset V σ.1 hb _)
    simp only [hz, MonoidalPreadditive.zero_tensor, comp_zero, zero_comp]

/-- Actual opposite-side cohomology classes have zero cup product. -/
theorem singularModuleCup_eq_zero_of_cover (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (p q n : ℕ) (h : p + q = n)
    (a : singularModuleCohomology k p X) (b : singularModuleCohomology k q X)
    (ha : singularModuleCohomologyMap k p (ContinuousMap.subtypeVal V) a = 0)
    (hb : singularModuleCohomologyMap k q (ContinuousMap.subtypeVal U) b = 0) :
    singularModuleCup k p q n h a b = 0 := by
  obtain ⟨φ, rfl, hφ⟩ := singularModuleCocycle_vanishing_on k p V a ha
  obtain ⟨ψ, rfl, hψ⟩ := singularModuleCocycle_vanishing_on k q U b hb
  let R := ModuleCat.of k k
  let W := moduleTwoSetCover U V
  have ho : ∀ i, IsOpen (W i) := by intro i; cases i <;> assumption
  have hc : ⋃ i, W i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ U ∪ V := hUV.symm ▸ Set.mem_univ x
    rcases hx with hx | hx
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
    · exact Set.mem_iUnion.mpr ⟨true, hx⟩
  let H : HomotopyEquiv ((TopCat.of X).singularCochainComplex R k R)
      ((((TopCat.of X).smallSingularSubcomplex W : SSet).chainComplex R).linearYonedaObj k R) :=
    (TauCeti.smallSingularChainHomotopyEquiv (X := TopCat.of X) R W ho hc).linearYonedaFunctorMap
      k R
  apply (H.toHomologyIso n).toLinearEquiv.injective
  change HomologicalComplex.homologyMap H.hom n _ =
    HomologicalComplex.homologyMap H.hom n 0
  rw [map_zero]
  rw [singularModuleCup, TopCat.singularCup_homologyπ
    (R := R) (S := R) (T := R) (M := R) (N := R) (P := R) (TopCat.of X) k
    (λ_ (ModuleCat.of k k)).inv (λ_ (ModuleCat.of k k)).hom p q n h φ ψ]
  apply cohomologyMap_class_eq_zero_of_cochain_eq_zero
  have hzero := singularCupCochain_small_eq_zero k U V p q n h
    (((TopCat.of X).singularCochainComplex R k R).iCycles p φ)
    (((TopCat.of X).singularCochainComplex R k R).iCycles q ψ) hφ hψ
  rw [TauCeti.ChainComplex.iCycles_cupCycles]
  dsimp only [H]
  rw [HomotopyEquiv.linearYonedaFunctorMap_hom]
  change (((TauCeti.ChainComplex.linearYonedaFunctor k R).map
    (TauCeti.smallSingularChainHomotopyEquiv (X := TopCat.of X) R W ho hc).hom.op).f n) _ = 0
  exact (TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply k R
    (TauCeti.smallSingularChainHomotopyEquiv (X := TopCat.of X) R W ho hc).hom.op n
    _).trans (by
      rw [TauCeti.smallSingularChainHomotopyEquiv_hom, Quiver.Hom.unop_op]
      change (SSet.chainComplexMap ((TopCat.of X).smallSingularSubcomplex W).ι R).f n ≫
        _ = (0 : (((TopCat.of X).smallSingularSubcomplex W : SSet).chainComplex R).X n ⟶ R)
      exact hzero)

end Smoothability
