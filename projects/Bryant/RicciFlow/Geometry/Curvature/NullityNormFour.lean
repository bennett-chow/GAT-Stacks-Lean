/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.Curvature

/-! # Curvature norm on the orthogonal complement of a null direction

Restrict the tensor to the three-plane, apply the algebraic three-dimensional
reconstruction, and contract. The sign difference between the standard
contraction and the geometric Ricci contraction disappears in their squares.
-/
open scoped BigOperators
open DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Geometry.Curvature

private theorem norm_identity_three
    (T : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (hs : AlgebraicCurvatureSymmetries3 T) :
    (∑ i, ∑ j, ∑ k, ∑ l, (T i j k l) ^ 2) + (standardScalar3 T) ^ 2 =
      4 * ∑ i, ∑ j, (standardRicci3 T i j) ^ 2 := by
  let r := standardRicci3 T
  have hsym (i j : Fin 3) : r j i = r i j := by
    dsimp only [r, standardRicci3]
    rw [hs.block_symm 0 i 0 j, hs.block_symm 1 i 1 j, hs.block_symm 2 i 2 j]
  have hrec (i j k l : Fin 3) := standardRiemannFromRicci3D_of_algebraic_curvature_symmetries
    hs i j k l
  calc
    _ = (∑ i, ∑ j, ∑ k, ∑ l, (standardRiemannFromRicciRhs3 T i j k l) ^ 2) +
        (standardScalar3 T) ^ 2 := by
          congr 1
          repeat' apply Finset.sum_congr rfl <;> intro _ _
          rw [hrec]
    _ = _ := by
      simp only [standardRiemannFromRicciRhs3, standardScalar3,
        ← show r = standardRicci3 T from rfl, Fin.sum_univ_three, delta3]
      norm_num
      rw [hsym 0 1, hsym 0 2, hsym 1 2]
      ring

/-- In an adapted orthonormal frame, the full squared curvature norm plus the
squared scalar trace is four times the squared Ricci norm. -/
theorem four_curvature_norm_identity_of_nullity
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (C : Fin 4 → Fin 4 → ℝ)
    (hf : ∀ i j k l, R i j k l = -R j i k l)
    (hl : ∀ i j k l, R i j k l = -R i j l k)
    (hp : ∀ i j k l, R i j k l = R k l i j)
    (h₀ : ∀ i j k, R i j 0 k = 0)
    (hc : ∀ i j, C i j = ∑ a, R a i j a) :
    (∑ i, ∑ j, ∑ k, ∑ l, (R i j k l) ^ 2) + (∑ i, C i i) ^ 2 =
      4 * ∑ i, ∑ j, (C i j) ^ 2 := by
  let T := fun i j k l : Fin 3 => R i.succ j.succ k.succ l.succ
  have hfirst (j k l : Fin 4) : R 0 j k l = 0 := (hp ..).trans (h₀ ..)
  have hsecond (i k l : Fin 4) : R i 0 k l = 0 := by rw [hf, hfirst, neg_zero]
  have hlast (i j k : Fin 4) : R i j k 0 = 0 := by rw [hl, h₀, neg_zero]
  have hs : AlgebraicCurvatureSymmetries3 T :=
    ⟨fun i j k l => hf j.succ i.succ k.succ l.succ,
     fun i j k l => hl i.succ j.succ l.succ k.succ,
     fun i j k l => hp k.succ l.succ i.succ j.succ⟩
  have hrow (j : Fin 4) : C 0 j = 0 := by simp [hc, hsecond]
  have hcol (j : Fin 4) : C j 0 = 0 := by simp [hc, h₀]
  have hrest (i j : Fin 3) : C i.succ j.succ = -standardRicci3 T i j := by
    rw [hc, Fin.sum_univ_succ, hfirst, zero_add, Fin.sum_univ_three]
    simp only [standardRicci3, T]
    rw [hl (0 : Fin 3).succ i.succ j.succ (0 : Fin 3).succ,
      hl (1 : Fin 3).succ i.succ j.succ (1 : Fin 3).succ,
      hl (2 : Fin 3).succ i.succ j.succ (2 : Fin 3).succ]
    ring
  have hsc : (∑ i, standardRicci3 T i i) = standardScalar3 T := Fin.sum_univ_three _
  simpa only [Fin.sum_univ_succ (n := 3), hfirst, hsecond, h₀, hlast, hrow, hcol,
    hrest, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_add, Finset.sum_neg_distrib,
    neg_sq, hsc] using (norm_identity_three T hs)

end RicciFlow.Geometry.Curvature
