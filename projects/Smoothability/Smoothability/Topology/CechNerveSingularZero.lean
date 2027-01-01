/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechNerveNaturality
public import Smoothability.Topology.SingularZeroCochain
public import TauCeti.AlgebraicTopology.Singular.Cech.DoubleComplex

/-! # Continuous Čech cochains in the zero-singular-degree row -/

public section
noncomputable section
open CategoryTheory Limits Preadditive TopologicalSpace Opposite
open scoped Simplicial

universe u

namespace Smoothability
variable {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
  {R A : Type u} [CommRing R] [AddCommGroup A] [Module R A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul R A]

/-- Evaluation of continuous Čech cochains on the original nerve is linear. -/
@[expose] def cechNerveCochainEvaluation (n : ℕ) :
    CechContinuousCochain (fun i => (U i : Set X)) A n →ₗ[R] (CechNerveSpace U n → A) where
  toFun := cechNerveCochainValue U n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Embed a continuous Čech cochain as an actual singular zero-cochain of the nerve space. -/
@[expose] def cechNerveSingularZeroCochain (n : ℕ) :
    CechContinuousCochain (fun i => (U i : Set X)) A n →ₗ[R]
      ((((TauCeti.TopCat.openCoverSingularBicomplex U (ModuleCat.of R R)).X n).X 0) ⟶
        ModuleCat.of R A) :=
  (singularZeroCochainLinear (R := R) (A := A) (CechNerveSpace U n)).comp
    (cechNerveCochainEvaluation U n)

/-- The row cochain on a singular vertex has the coefficient given by the original intersection. -/
@[reassoc]
theorem ι_cechNerveSingularZeroCochain (n : ℕ)
    (c : CechContinuousCochain (fun i => (U i : Set X)) A n)
    (x : (TopCat.toSSet.obj (CechNerveSpace U n)) _⦋0⦌) :
    (TopCat.toSSet.obj (CechNerveSpace U n)).ιChainComplex x ≫
      cechNerveSingularZeroCochain (R := R) U n c =
        ModuleCat.ofHom (LinearMap.toSpanSingleton R A
          (cechNerveCochainValue U n c (TopCat.toSSetObj₀Equiv x))) :=
  ι_singularZeroCochain _ _ _

/-- Discrete continuous coefficients annihilate the original singular-edge boundary. -/
theorem cechNerveSingularZeroCochain_vertical [DiscreteTopology A] (n : ℕ)
    (c : CechContinuousCochain (fun i => (U i : Set X)) A n) :
    ((TauCeti.TopCat.openCoverSingularBicomplex U (ModuleCat.of R R)).X n).d 1 0 ≫
      cechNerveSingularZeroCochain (R := R) U n c = 0 := by
  apply singularZeroCochain_boundary
  intro s
  exact cechNerveCochainValue_constant U n c
    ((CechNerveSpace U n).toSSetObjEquiv _ s) _ _

/-- Restriction of the original Čech cochain agrees with the actual singular chain map on a face. -/
theorem cechNerveSingularZeroCochain_face (n : ℕ) (i : Fin (n + 2))
    (c : CechContinuousCochain (fun i => (U i : Set X)) A n) :
    ((TauCeti.TopCat.openCoverSingularNerve U (ModuleCat.of R R)).δ i).f 0 ≫
      cechNerveSingularZeroCochain (R := R) U n c =
        cechNerveSingularZeroCochain U (n + 1)
          (cechContinuousPullback (fun i => (U i : Set X)) i.succAbove c) := by
  change (SSet.chainComplexMap
      (TopCat.toSSet.map ((TauCeti.TopCat.openCoverArrow U).cechNerve.δ i))
        (ModuleCat.of R R)).f 0 ≫ singularZeroCochain _ _ = singularZeroCochain _ _
  rw [singularZeroCochain_natural]
  apply congrArg (singularZeroCochain (R := R) (CechNerveSpace U (n + 1)))
  funext x
  exact cechNerveCochainValue_pullback U i.succAbove c x

/-- The horizontal singular-chain boundary gives exactly the original Čech differential. -/
theorem cechNerveSingularZeroCochain_horizontal (n : ℕ)
    (c : CechContinuousCochain (fun i => (U i : Set X)) A n) :
    ((TauCeti.TopCat.openCoverSingularBicomplex U (ModuleCat.of R R)).d (n + 1) n).f 0 ≫
      cechNerveSingularZeroCochain (R := R) U n c =
        cechNerveSingularZeroCochain U (n + 1)
          (cechContinuousDifferential (R := R) (fun i => (U i : Set X)) n c) := by
  rw [TauCeti.TopCat.openCoverSingularBicomplex_d]
  change HomologicalComplex.Hom.fAddMonoidHom 0
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      (TauCeti.TopCat.openCoverSingularNerve U (ModuleCat.of R R)).δ i) ≫ _ = _
  rw [map_sum]
  simp only [HomologicalComplex.Hom.fAddMonoidHom_apply, HomologicalComplex.zsmul_f_apply,
    sum_comp, zsmul_comp, cechNerveSingularZeroCochain_face]
  rw [cechContinuousDifferential_eq_sum, map_sum]
  simp only [map_zsmul]

end Smoothability
