/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoSquareFourValues
public import Mathlib.Tactic.FinCases
/-! # Tetrahedron relations on actual simplicial cocycles. -/
open CategoryTheory
open scoped Simplicial BigOperators
public section
namespace Smoothability
@[expose] def triangleFace {n : ℕ} (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k) :
    SimplexCategory.mk 2 ⟶ SimplexCategory.mk n :=
  SimplexCategory.mkHom ⟨![i, j, k], Fin.monotone_iff_le_succ.mpr (by
    intro x
    fin_cases x
    · exact hij
    · exact hjk)⟩
/-- Restricting a triangle along an original simplex map retains its three vertices. -/
theorem triangleFace_comp {m n : ℕ} (i j k : Fin (m + 1)) (hij : i ≤ j) (hjk : j ≤ k)
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    triangleFace i j k hij hjk ≫ f = triangleFace
      (f.toOrderHom i) (f.toOrderHom j) (f.toOrderHom k)
      (f.toOrderHom.monotone hij) (f.toOrderHom.monotone hjk) := by
  ext x
  fin_cases x <;> rfl
variable {K : SSet.{0}}
theorem triangleFace_map_comp {m n : ℕ} (i j k : Fin (m + 1))
    (hij : i ≤ j) (hjk : j ≤ k) (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (σ : K _⦋n⦌) :
    K.map (triangleFace i j k hij hjk).op (K.map f.op σ) =
      K.map (triangleFace (f.toOrderHom i) (f.toOrderHom j) (f.toOrderHom k)
        (f.toOrderHom.monotone hij) (f.toOrderHom.monotone hjk)).op σ := by
  rw [← Functor.map_comp_apply, ← op_comp, triangleFace_comp]

theorem modTwoCocycle_tetrahedron {n : ℕ} (a : ModTwoCochainValues K 2)
    (ha : modTwoValueDifferential a = 0) (σ : K _⦋n⦌)
    (f : SimplexCategory.mk 3 ⟶ SimplexCategory.mk n) :
    a (K.map (triangleFace (f.toOrderHom 1) (f.toOrderHom 2) (f.toOrderHom 3)
        (f.toOrderHom.monotone (by decide)) (f.toOrderHom.monotone (by decide))).op σ) =
      a (K.map (triangleFace (f.toOrderHom 0) (f.toOrderHom 2) (f.toOrderHom 3)
        (f.toOrderHom.monotone (by decide)) (f.toOrderHom.monotone (by decide))).op σ) +
      a (K.map (triangleFace (f.toOrderHom 0) (f.toOrderHom 1) (f.toOrderHom 3)
        (f.toOrderHom.monotone (by decide)) (f.toOrderHom.monotone (by decide))).op σ) +
      a (K.map (triangleFace (f.toOrderHom 0) (f.toOrderHom 1) (f.toOrderHom 2)
        (f.toOrderHom.monotone (by decide)) (f.toOrderHom.monotone (by decide))).op σ) := by
  have h := congrFun ha (K.map f.op σ)
  simp only [modTwoValueDifferential, Fin.sum_univ_succ,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Pi.zero_apply, SimplicialObject.δ_def, ← Functor.map_comp_apply, ← op_comp] at h
  have hf (i : Fin 4) : SimplexCategory.δ i ≫ f = triangleFace
      (f.toOrderHom (i.succAbove 0)) (f.toOrderHom (i.succAbove 1))
      (f.toOrderHom (i.succAbove 2))
      (f.toOrderHom.monotone ((Fin.strictMono_succAbove i).monotone (by decide)))
      (f.toOrderHom.monotone ((Fin.strictMono_succAbove i).monotone (by decide))) := by
    ext j
    fin_cases j <;> rfl
  simp only [hf] at h
  norm_num [Fin.succAbove] at h
  simpa only [add_assoc] using (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
end Smoothability
