/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoFaceParity
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Fin
/-! # Natural finite face-pair operations on actual simplicial cochain values. -/
public section

open CategoryTheory Opposite
open scoped Simplicial BigOperators
namespace Smoothability
abbrev ModTwoFacePair (p q n : ℕ) :=
  (SimplexCategory.mk p ⟶ SimplexCategory.mk n) ×
    (SimplexCategory.mk q ⟶ SimplexCategory.mk n)
abbrev ModTwoCochainValues (K : SSet.{0}) (n : ℕ) := K _⦋n⦌ → ZMod 2
@[expose] def modTwoValueDifferential {K : SSet.{0}} {n : ℕ} (a : ModTwoCochainValues K n) :
    ModTwoCochainValues K (n + 1) := fun σ => ∑ i : Fin (n + 2), a (K.δ i σ)
@[expose] def modTwoFaceEval {K : SSet.{0}} {p q n : ℕ} (l : List (ModTwoFacePair p q n))
    (a : ModTwoCochainValues K p) (b : ModTwoCochainValues K q) :
    ModTwoCochainValues K n := fun σ =>
  (l.map (fun t => a (K.map t.1.op σ) * b (K.map t.2.op σ))).sum
@[expose] def modTwoFaceBoundaryOut {p q n : ℕ} (l : List (ModTwoFacePair p q n)) :
    List (ModTwoFacePair p q (n + 1)) :=
  (List.ofFn (fun i : Fin (n + 2) =>
    l.map (fun t => (t.1 ≫ SimplexCategory.δ i, t.2 ≫ SimplexCategory.δ i)))).flatten
@[expose] def modTwoFaceBoundaryLeft {p q n : ℕ} (l : List (ModTwoFacePair (p + 1) q n)) :
    List (ModTwoFacePair p q n) :=
  (l.map (fun t => List.ofFn (fun i : Fin (p + 2) =>
    (SimplexCategory.δ i ≫ t.1, t.2)))).flatten
@[expose] def modTwoFaceBoundaryRight {p q n : ℕ} (l : List (ModTwoFacePair p (q + 1) n)) :
    List (ModTwoFacePair p q n) :=
  (l.map (fun t => List.ofFn (fun i : Fin (q + 2) =>
    (t.1, SimplexCategory.δ i ≫ t.2)))).flatten
variable {K : SSet.{0}} {p q n : ℕ}
theorem modTwoFaceEval_append (l m : List (ModTwoFacePair p q n))
    (a : ModTwoCochainValues K p) (b : ModTwoCochainValues K q) :
    modTwoFaceEval (l ++ m) a b = modTwoFaceEval l a b + modTwoFaceEval m a b := by
  funext σ
  simp only [modTwoFaceEval, List.map_append, List.sum_append, Pi.add_apply]
theorem modTwoFaceEval_boundaryOut (l : List (ModTwoFacePair p q n))
    (a : ModTwoCochainValues K p) (b : ModTwoCochainValues K q) :
    modTwoFaceEval (modTwoFaceBoundaryOut l) a b =
      modTwoValueDifferential (modTwoFaceEval l a b) := by
  funext σ
  simp only [modTwoFaceEval, modTwoFaceBoundaryOut, modTwoValueDifferential,
    List.map_flatten, List.sum_flatten, List.map_map, List.map_ofFn, List.sum_ofFn,
    op_comp, Functor.map_comp_apply, Function.comp_def, SimplicialObject.δ_def]
theorem modTwoFaceEval_boundaryLeft (l : List (ModTwoFacePair (p + 1) q n))
    (a : ModTwoCochainValues K p) (b : ModTwoCochainValues K q) :
    modTwoFaceEval (modTwoFaceBoundaryLeft l) a b =
      modTwoFaceEval l (modTwoValueDifferential a) b := by
  funext σ
  simp only [modTwoFaceEval, modTwoFaceBoundaryLeft, modTwoValueDifferential,
    List.map_flatten, List.sum_flatten, List.map_map, List.map_ofFn, List.sum_ofFn,
    op_comp, Functor.map_comp_apply, Function.comp_def, SimplicialObject.δ_def, Finset.sum_mul]
theorem modTwoFaceEval_boundaryRight (l : List (ModTwoFacePair p (q + 1) n))
    (a : ModTwoCochainValues K p) (b : ModTwoCochainValues K q) :
    modTwoFaceEval (modTwoFaceBoundaryRight l) a b =
      modTwoFaceEval l a (modTwoValueDifferential b) := by
  funext σ
  simp only [modTwoFaceEval, modTwoFaceBoundaryRight, modTwoValueDifferential,
    List.map_flatten, List.sum_flatten, List.map_map, List.map_ofFn, List.sum_ofFn,
    op_comp, Functor.map_comp_apply, Function.comp_def, SimplicialObject.δ_def, Finset.mul_sum]
theorem modTwoFaceEval_zero_left (l : List (ModTwoFacePair p q n))
    (b : ModTwoCochainValues K q) : modTwoFaceEval l 0 b = 0 := by
  funext σ
  simp [modTwoFaceEval]
theorem modTwoFaceEval_zero_right (l : List (ModTwoFacePair p q n))
    (a : ModTwoCochainValues K p) : modTwoFaceEval l a 0 = 0 := by
  funext σ
  simp [modTwoFaceEval]
theorem modTwoFaceEval_add_left (l : List (ModTwoFacePair p q n))
    (a c : ModTwoCochainValues K p) (b : ModTwoCochainValues K q) :
    modTwoFaceEval l (a + c) b = modTwoFaceEval l a b + modTwoFaceEval l c b := by
  funext σ
  simp only [modTwoFaceEval, Pi.add_apply, add_mul, List.sum_map_add]
theorem modTwoFaceEval_add_right (l : List (ModTwoFacePair p q n))
    (a : ModTwoCochainValues K p) (b c : ModTwoCochainValues K q) :
    modTwoFaceEval l a (b + c) = modTwoFaceEval l a b + modTwoFaceEval l a c := by
  funext σ
  simp only [modTwoFaceEval, Pi.add_apply, mul_add, List.sum_map_add]
theorem modTwoFaceEval_swap (l : List (ModTwoFacePair p q n))
    (a : ModTwoCochainValues K p) (b : ModTwoCochainValues K q) :
    modTwoFaceEval (l.map Prod.swap) b a = modTwoFaceEval l a b := by
  funext σ
  simp only [modTwoFaceEval, List.map_map, Function.comp_def, Prod.swap,
    mul_comm]
theorem modTwoFaceEval_natural {L : SSet.{0}} (f : K ⟶ L)
    (l : List (ModTwoFacePair p q n)) (a : ModTwoCochainValues L p)
    (b : ModTwoCochainValues L q) (σ : K _⦋n⦌) :
    modTwoFaceEval l (fun τ => a (f.app _ τ)) (fun τ => b (f.app _ τ)) σ =
      modTwoFaceEval l a b (f.app _ σ) := by
  simp only [modTwoFaceEval, NatTrans.naturality_apply]
/-- A checked parity cancellation of face terms proves equality of actual cochain values. -/
theorem modTwoFaceEval_eq_of_faceParity (l m : List (ModTwoFacePair p q n))
    (h : faceParity (l ++ m) = ∅)
    (a : ModTwoCochainValues K p) (b : ModTwoCochainValues K q) :
    modTwoFaceEval l a b = modTwoFaceEval m a b := by
  funext σ
  exact eval_eq_of_faceParity h (fun t => a (K.map t.1.op σ) * b (K.map t.2.op σ))

/-- The universal cochain homotopy follows from a finite, kernel-checkable face certificate. -/
theorem modTwoFaceEval_differential_of_certificate
    (f : List (ModTwoFacePair p q n))
    (l : List (ModTwoFacePair (p + 1) q (n + 1)))
    (r : List (ModTwoFacePair p (q + 1) (n + 1)))
    (g : List (ModTwoFacePair p q (n + 1)))
    (h : List (ModTwoFacePair q p (n + 1)))
    (cert : faceParity (modTwoFaceBoundaryOut f ++
      (modTwoFaceBoundaryLeft l ++ modTwoFaceBoundaryRight r ++ g ++ h.map Prod.swap)) = ∅)
    (a : ModTwoCochainValues K p) (b : ModTwoCochainValues K q) :
    modTwoValueDifferential (modTwoFaceEval f a b) =
      modTwoFaceEval l (modTwoValueDifferential a) b +
      modTwoFaceEval r a (modTwoValueDifferential b) +
      modTwoFaceEval g a b + modTwoFaceEval h b a := by
  have he := modTwoFaceEval_eq_of_faceParity _ _ cert a b
  simpa only [modTwoFaceEval_append, modTwoFaceEval_boundaryOut,
    modTwoFaceEval_boundaryLeft, modTwoFaceEval_boundaryRight, modTwoFaceEval_swap] using he

theorem modTwoValueDifferential_original {n : ℕ}
    (a : (K.chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))).X n ⟶
      ModuleCat.of (ZMod 2) (ZMod 2)) :
    TauCeti.cochainValuesEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) K (n + 1)
        ((K.chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))).d (n + 1) n ≫ a) =
      modTwoValueDifferential
        (TauCeti.cochainValuesEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) K n a) := by
  funext σ
  simp only [TauCeti.cochainValuesEquiv_d, modTwoValueDifferential,
    ← Int.cast_smul_eq_zsmul (ZMod 2), Int.cast_pow, Int.cast_neg, Int.cast_one,
    CharTwo.neg_eq, one_pow, one_smul]

/-- The actual mod-two face differential is additive. -/
theorem modTwoValueDifferential_add (a b : ModTwoCochainValues K n) :
    modTwoValueDifferential (a + b) =
      modTwoValueDifferential a + modTwoValueDifferential b := by
  funext σ
  simp only [modTwoValueDifferential, Pi.add_apply, Finset.sum_add_distrib]

/-- The actual mod-two face differential preserves zero. -/
theorem modTwoValueDifferential_zero :
    modTwoValueDifferential (0 : ModTwoCochainValues K n) = 0 := by
  funext σ
  simp [modTwoValueDifferential]

/-- The differential squares to zero because it is the original chain differential dualized. -/
theorem modTwoValueDifferential_squared (a : ModTwoCochainValues K n) :
    modTwoValueDifferential (modTwoValueDifferential a) = 0 := by
  let φ := (TauCeti.cochainValuesEquiv (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2)) K n).symm a
  have hv : TauCeti.cochainValuesEquiv (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) K n φ = a := LinearEquiv.apply_symm_apply _ _
  rw [← hv, ← modTwoValueDifferential_original, ← modTwoValueDifferential_original,
    ← Category.assoc, HomologicalComplex.d_comp_d, Limits.zero_comp, map_zero]

end Smoothability
