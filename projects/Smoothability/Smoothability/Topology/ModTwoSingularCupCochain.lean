/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoSquareFourCochain
public import Smoothability.Topology.ModuleCupSupport
public import Smoothability.Topology.ModTwoCupTwoTables
/-! # The original singular cup cochain in mod-two face coordinates. -/
public section
open CategoryTheory MonoidalCategory
open scoped Simplicial
noncomputable section
namespace Smoothability
variable (X : Type) [TopologicalSpace X]
local notation "R" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "K" => TopCat.toSSet.obj (TopCat.of X)
local notation "C" => modTwoSimplicialCochains K
local notation "V" => modTwoSimplicialCochainValuesEquiv K

@[expose] def modTwoSingularCupCochain (p q n : ℕ) (h : p + q = n)
    (a : (C).X p) (b : (C).X q) : (C).X n :=
  TauCeti.ChainComplex.cupCochain (ZMod 2)
    ((TopCat.of X).alexanderWhitneyDiagonal (λ_ R).inv) (λ_ R).hom p q n h a b

@[expose] def modTwoSingularCupCocycle (p q n : ℕ) (h : p + q = n)
    (a : (C).cycles p) (b : (C).cycles q) : (C).cycles n :=
  TauCeti.ChainComplex.cupCycles (ZMod 2)
    ((TopCat.of X).alexanderWhitneyDiagonal (λ_ R).inv) (λ_ R).hom p q n h a b

theorem modTwoSingularCupCocycle_iCycles (p q n : ℕ) (h : p + q = n)
    (a : (C).cycles p) (b : (C).cycles q) :
    (C).iCycles n (modTwoSingularCupCocycle X p q n h a b) =
      modTwoSingularCupCochain X p q n h ((C).iCycles p a) ((C).iCycles q b) :=
  TauCeti.ChainComplex.iCycles_cupCycles _ _ _ _ _ _ _ _

theorem modTwoSingularCupCocycle_homologyπ (p q n : ℕ) (h : p + q = n)
    (a : (C).cycles p) (b : (C).cycles q) :
    (C).homologyπ n (modTwoSingularCupCocycle X p q n h a b) =
      singularModuleCup (ZMod 2) p q n h ((C).homologyπ p a) ((C).homologyπ q b) :=
  (TopCat.singularCup_homologyπ (TopCat.of X) (ZMod 2) (λ_ R).inv (λ_ R).hom p q n h a b).symm

theorem modTwoSingularCupCochain_values_apply (p q n : ℕ) (h : p + q = n)
    (a : (C).X p) (b : (C).X q) (σ : K _⦋n⦌) :
    V n (modTwoSingularCupCochain X p q n h a b) σ =
      V p a
      ((K).map (SimplexCategory.subinterval 0 p (by omega)).op σ) *
      V q b
      ((K).map (SimplexCategory.subinterval p q (by omega)).op σ) := by
  have he := ConcreteCategory.congr_hom
    (TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal (k := ZMod 2) (TopCat.of X)
      (λ_ R).inv (λ_ R).hom p q n h a b σ) (1 : ZMod 2)
  let af : ((K).chainComplex R).X p ⟶ R := a
  let bf : ((K).chainComplex R).X q ⟶ R := b
  let cf : ((K).chainComplex R).X n ⟶ R := modTwoSingularCupCochain X p q n h a b
  change TauCeti.cochainValuesEquiv (ZMod 2) R K n cf σ =
    TauCeti.cochainValuesEquiv (ZMod 2) R K p af
      ((K).map (SimplexCategory.subinterval 0 p (by omega)).op σ) *
    TauCeti.cochainValuesEquiv (ZMod 2) R K q bf
      ((K).map (SimplexCategory.subinterval p q (by omega)).op σ)
  rw [TauCeti.cochainValuesEquiv_apply, TauCeti.cochainValuesEquiv_apply,
    TauCeti.cochainValuesEquiv_apply]
  exact he.trans (by rfl)

theorem modTwoSingularCupCochain_values_2_2 (a : (C).X 2) (b : (C).X 2) :
    V 4 (modTwoSingularCupCochain X 2 2 4 rfl a b) =
      modTwoFaceEval cupFace0_2_2 (V 2 a) (V 2 b) := by
  funext σ
  rw [modTwoSingularCupCochain_values_apply]
  have hf : SimplexCategory.subinterval (n := 4) 0 2 (by decide) =
      SimplexCategory.mkHom ⟨![0, 1, 2], by decide⟩ := by
    ext i
    fin_cases i <;> rfl
  have hb : SimplexCategory.subinterval (n := 4) 2 2 (by decide) =
      SimplexCategory.mkHom ⟨![2, 3, 4], by decide⟩ := by
    ext i
    fin_cases i <;> rfl
  rw [hf, hb]
  simp only [modTwoFaceEval, cupFace0_2_2, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

theorem modTwoSingularCupCochain_values_4_2 (a : (C).X 4) (b : (C).X 2) :
    V 6 (modTwoSingularCupCochain X 4 2 6 rfl a b) =
      modTwoFaceEval cupFace0_4_2 (V 4 a) (V 2 b) := by
  funext σ
  rw [modTwoSingularCupCochain_values_apply]
  have hf : SimplexCategory.subinterval (n := 6) 0 4 (by decide) =
      SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4], by decide⟩ := by
    ext i
    fin_cases i <;> rfl
  have hb : SimplexCategory.subinterval (n := 6) 4 2 (by decide) =
      SimplexCategory.mkHom ⟨![4, 5, 6], by decide⟩ := by
    ext i
    fin_cases i <;> rfl
  rw [hf, hb]
  simp only [modTwoFaceEval, cupFace0_4_2, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

theorem modTwoSingularCupCochain_values_3_3 (a : (C).X 3) (b : (C).X 3) :
    V 6 (modTwoSingularCupCochain X 3 3 6 rfl a b) =
      modTwoFaceEval cupFace0_3_3 (V 3 a) (V 3 b) := by
  funext σ
  rw [modTwoSingularCupCochain_values_apply]
  have hf : SimplexCategory.subinterval (n := 6) 0 3 (by decide) =
      SimplexCategory.mkHom ⟨![0, 1, 2, 3], by decide⟩ := by
    ext i
    fin_cases i <;> rfl
  have hb : SimplexCategory.subinterval (n := 6) 3 3 (by decide) =
      SimplexCategory.mkHom ⟨![3, 4, 5, 6], by decide⟩ := by
    ext i
    fin_cases i <;> rfl
  rw [hf, hb]
  simp only [modTwoFaceEval, cupFace0_3_3, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

theorem modTwoSingularCupCochain_values_2_4 (a : (C).X 2) (b : (C).X 4) :
    V 6 (modTwoSingularCupCochain X 2 4 6 rfl a b) =
      modTwoFaceEval cupFace0_2_4 (V 2 a) (V 4 b) := by
  funext σ
  rw [modTwoSingularCupCochain_values_apply]
  have hf : SimplexCategory.subinterval (n := 6) 0 2 (by decide) =
      SimplexCategory.mkHom ⟨![0, 1, 2], by decide⟩ := by
    ext i
    fin_cases i <;> rfl
  have hb : SimplexCategory.subinterval (n := 6) 2 4 (by decide) =
      SimplexCategory.mkHom ⟨![2, 3, 4, 5, 6], by decide⟩ := by
    ext i
    fin_cases i <;> rfl
  rw [hf, hb]
  simp only [modTwoFaceEval, cupFace0_2_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
end Smoothability
