/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoSquareFourValues
public import TauCeti.AlgebraicTopology.Cohomology.Basic
/-! # Degree-four square on the original simplicial cochain complex

The cup-two formula is transported through the original simplex-value equivalence.
Explicit cup-three and mixed-degree primitives prove additivity on classes and independence
of representatives. The original simplicial pullback commutes with the construction.
-/

public section
open CategoryTheory
open scoped Simplicial
noncomputable section
namespace Smoothability
abbrev modTwoSimplicialCochains (K : SSet.{0}) : CochainComplex (ModuleCat (ZMod 2)) ℕ :=
  (K.chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))).linearYonedaObj (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2))
variable (K : SSet.{0})
local notation "C" => modTwoSimplicialCochains K
@[expose] def modTwoSimplicialCochainValuesEquiv (n : ℕ) :
    (C).X n ≃ₗ[ℤ] ModTwoCochainValues K n :=
  TauCeti.cochainValuesEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) K n
local notation "V" => modTwoSimplicialCochainValuesEquiv K

theorem modTwoSimplicialCochains_d_values (n : ℕ) (a : (C).X n) :
    V (n + 1) ((C).d n (n + 1) a) = modTwoValueDifferential (V n a) :=
  modTwoValueDifferential_original a

@[expose] def modTwoSimplicialSquareCochain (a : (C).X 4) : (C).X 6 :=
  (V 6).symm (modTwoSquareFourValue (V 4 a))
theorem modTwoSimplicialSquareCochain_values (a : (C).X 4) :
    V 6 (modTwoSimplicialSquareCochain K a) = modTwoSquareFourValue (V 4 a) :=
  (V 6).apply_symm_apply _
theorem modTwoSimplicialSquareCochain_closed (a : (C).X 4) (ha : (C).d 4 5 a = 0) :
    (C).d 6 7 (modTwoSimplicialSquareCochain K a) = 0 := by
  apply (V 7).injective
  rw [modTwoSimplicialCochains_d_values, modTwoSimplicialSquareCochain_values, map_zero]
  apply modTwoSquareFourValue_closed
  rw [← modTwoSimplicialCochains_d_values, ha, map_zero]

@[expose] def modTwoSimplicialSquareCocycle (a : (C).cycles 4) : (C).cycles 6 :=
  (C).moduleCatCyclesMk (modTwoSimplicialSquareCochain K ((C).iCycles 4 a)) 7 (by simp)
    (modTwoSimplicialSquareCochain_closed K _ (by
      rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
      rfl))
theorem modTwoSimplicialSquareCocycle_iCycles (a : (C).cycles 4) :
    (C).iCycles 6 (modTwoSimplicialSquareCocycle K a) =
      modTwoSimplicialSquareCochain K ((C).iCycles 4 a) :=
  (C).iCycles_moduleCatCyclesMk _ _ _ _ _

theorem modTwoSimplicialSquareCocycle_class_add (a b : (C).cycles 4) :
    (C).homologyπ 6 (modTwoSimplicialSquareCocycle K (a + b)) =
      (C).homologyπ 6 (modTwoSimplicialSquareCocycle K a) +
      (C).homologyπ 6 (modTwoSimplicialSquareCocycle K b) := by
  rw [← map_add]
  apply (C).moduleCat_homologyπ_eq_of_iCycles_sub_eq_d
    ((V 5).symm (modTwoFaceEval cupFace3_4_4 (V 4 ((C).iCycles 4 a)) (V 4 ((C).iCycles 4 b))))
  apply (V 6).injective
  simp only [map_sub, map_add, modTwoSimplicialSquareCocycle_iCycles,
    modTwoSimplicialSquareCochain_values, modTwoSimplicialCochains_d_values,
    LinearEquiv.apply_symm_apply]
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm (modTwoValueDifferential _)]
  apply modTwoSquareFourValue_add_boundary
  · rw [← modTwoSimplicialCochains_d_values, ← ModuleCat.comp_apply,
      HomologicalComplex.iCycles_d]
    exact (V 5).map_zero
  · rw [← modTwoSimplicialCochains_d_values, ← ModuleCat.comp_apply,
      HomologicalComplex.iCycles_d]
    exact (V 5).map_zero

theorem modTwoSimplicialSquareCocycle_class_eq (a b : (C).cycles 4)
    (hab : (C).homologyπ 4 a = (C).homologyπ 4 b) :
    (C).homologyπ 6 (modTwoSimplicialSquareCocycle K a) =
      (C).homologyπ 6 (modTwoSimplicialSquareCocycle K b) := by
  have hz : (C).homologyπ 4 (a - b) = 0 := by rw [map_sub, hab, sub_self]
  obtain ⟨c, hc⟩ := ((C).moduleCat_homologyπ_eq_zero_iff
    (CochainComplex.prev_nat_succ 3) (a - b)).mp hz
  have hd : (C).iCycles 4 a - (C).iCycles 4 b = (C).d 3 4 c := by
    have he := congrArg ((C).iCycles 4) hc
    simpa only [map_sub, ← ModuleCat.comp_apply, HomologicalComplex.toCycles_i] using he.symm
  have hv : V 4 ((C).iCycles 4 a) =
      V 4 ((C).iCycles 4 b) + modTwoValueDifferential (V 3 c) := by
    have he := congrArg (V 4) (sub_eq_iff_eq_add.mp hd)
    rw [map_add, modTwoSimplicialCochains_d_values] at he
    exact he.trans (add_comm _ _)
  apply (C).moduleCat_homologyπ_eq_of_iCycles_sub_eq_d
    ((V 5).symm (modTwoFaceEval cupFace2_3_4 (V 3 c)
      (modTwoValueDifferential (V 3 c)) + modTwoFaceEval cupFace1_3_3 (V 3 c) (V 3 c) +
      modTwoFaceEval cupFace3_4_4 (V 4 ((C).iCycles 4 b))
        (modTwoValueDifferential (V 3 c))))
  apply (V 6).injective
  simp only [map_sub, modTwoSimplicialSquareCocycle_iCycles,
    modTwoSimplicialSquareCochain_values, modTwoSimplicialCochains_d_values,
    LinearEquiv.apply_symm_apply]
  rw [hv]
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm (modTwoValueDifferential _)]
  apply modTwoSquareFourValue_change
  rw [← modTwoSimplicialCochains_d_values, ← ModuleCat.comp_apply,
    HomologicalComplex.iCycles_d]
  exact (V 5).map_zero


theorem modTwoSimplicialCochains_map_values {L : SSet.{0}} (f : K ⟶ L)
    (n : ℕ) (a : (modTwoSimplicialCochains L).X n) (σ : K _⦋n⦌) :
    V n ((SSet.cochainComplexMap (R := ModuleCat.of (ZMod 2) (ZMod 2))
      (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2)) f).f n a) σ =
      modTwoSimplicialCochainValuesEquiv L n a (f.app _ σ) :=
  TauCeti.cochainValuesEquiv_chainComplexMap (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2)) K f n a σ

theorem modTwoSimplicialSquareCochain_natural {L : SSet.{0}} (f : K ⟶ L)
    (a : (modTwoSimplicialCochains L).X 4) :
    (SSet.cochainComplexMap (R := ModuleCat.of (ZMod 2) (ZMod 2))
      (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2)) f).f 6
      (modTwoSimplicialSquareCochain L a) =
    modTwoSimplicialSquareCochain K
      ((SSet.cochainComplexMap (R := ModuleCat.of (ZMod 2) (ZMod 2))
        (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2)) f).f 4 a) := by
  apply (V 6).injective
  have hv : V 4 ((SSet.cochainComplexMap (R := ModuleCat.of (ZMod 2) (ZMod 2))
      (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2)) f).f 4 a) =
      fun τ => modTwoSimplicialCochainValuesEquiv L 4 a (f.app _ τ) :=
    funext (modTwoSimplicialCochains_map_values K f 4 a)
  funext σ
  rw [modTwoSimplicialCochains_map_values, modTwoSimplicialSquareCochain_values,
    modTwoSimplicialSquareCochain_values, hv]
  exact (modTwoSquareFourValue_natural f _ σ).symm

theorem modTwoSimplicialSquareCocycle_natural {L : SSet.{0}} (f : K ⟶ L)
    (a : (modTwoSimplicialCochains L).cycles 4) :
    HomologicalComplex.cyclesMap
      (SSet.cochainComplexMap (R := ModuleCat.of (ZMod 2) (ZMod 2))
        (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2)) f) 6
      (modTwoSimplicialSquareCocycle L a) =
      modTwoSimplicialSquareCocycle K (HomologicalComplex.cyclesMap
        (SSet.cochainComplexMap (R := ModuleCat.of (ZMod 2) (ZMod 2))
          (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2)) f) 4 a) := by
  apply (C).moduleCat_iCycles_injective 6
  rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply,
    modTwoSimplicialSquareCocycle_iCycles, modTwoSimplicialSquareCocycle_iCycles,
    modTwoSimplicialSquareCochain_natural]
  exact congrArg (modTwoSimplicialSquareCochain K) (ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i
      (SSet.cochainComplexMap (R := ModuleCat.of (ZMod 2) (ZMod 2))
        (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2)) f) 4) a).symm

end Smoothability
