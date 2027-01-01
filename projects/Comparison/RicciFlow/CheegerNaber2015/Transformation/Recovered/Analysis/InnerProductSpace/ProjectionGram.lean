/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.GramBounds
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Projection estimates robust under entrywise Gram error. -/
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
namespace Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

/-- Small mixed products control the canonical projection, with a robust error
term for a frame whose Gram matrix may degenerate on a small set. -/
theorem norm_starProjection_span_le_gram_error (u : Fin n → E) (w : E) :
    ‖(span ℝ (Set.range u)).starProjection w‖ ≤
      2 * ∑ i, |inner ℝ (u i) w| + 2 * (n : ℝ) * ‖w‖ *
        ∑ i, ∑ j, |inner ℝ (u i) (u j) - if i = j then 1 else 0| := by
  classical
  let S := span ℝ (Set.range u)
  let p := S.starProjection w
  let δ := ∑ i, ∑ j, |inner ℝ (u i) (u j) - if i = j then 1 else 0|
  have hδ : 0 ≤ δ := sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _
  have hm : 0 ≤ ∑ i, |inner ℝ (u i) w| := sum_nonneg fun i _ => abs_nonneg _
  change ‖p‖ ≤ 2 * ∑ i, |inner ℝ (u i) w| + 2 * (n : ℝ) * ‖w‖ * δ
  by_cases hsmall : (n : ℝ) * δ ≤ 1 / 2
  · obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun ℝ).mp (S.starProjection_apply_mem w)
    change ∑ i, a i • u i = p at ha
    have herr (i j : Fin n) : |inner ℝ (u i) (u j) - if i = j then 1 else 0| ≤ δ := by
      have hi : (∑ j, |inner ℝ (u i) (u j) - if i = j then 1 else 0|) ≤ δ :=
        single_le_sum (fun k _ => sum_nonneg fun j _ => abs_nonneg
          (inner ℝ (u k) (u j) - if k = j then 1 else 0)) (mem_univ i)
      exact (single_le_sum (fun j _ => abs_nonneg _) (mem_univ j)).trans hi
    have hnorm : a ⬝ᵥ ((show Matrix (Fin n) (Fin n) ℝ from
        fun i j => inner ℝ (u i) (u j)) *ᵥ a) = ‖p‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← ha]
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
        Matrix.mulVec, dotProduct, mul_sum]
      congr 1
      funext i
      congr 1
      funext j
      have hs : inner ℝ (u j) (u i) = inner ℝ (u i) (u j) := real_inner_comm _ _
      rw [hs]
      ring
    have hgram := Matrix.abs_dotProduct_sub_self_le_of_entrywise_close hδ herr a
    rw [hnorm] at hgram
    have hasum : 0 ≤ ∑ i, (a i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have hcoeff : ∑ i, (a i) ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
      have hlow := (abs_le.mp hgram).1
      have hh := mul_le_mul_of_nonneg_right hsmall hasum
      nlinarith
    have hai (i : Fin n) : |a i| ≤ 2 * ‖p‖ := by
      have hi : (a i) ^ 2 ≤ ∑ j, (a j) ^ 2 :=
        single_le_sum (fun j _ => sq_nonneg _) (mem_univ i)
      nlinarith [norm_nonneg p, sq_abs (a i), sq_nonneg (|a i| - 2 * ‖p‖)]
    have hpw : inner ℝ p w = ‖p‖ ^ 2 := by
      have hh := S.starProjection_inner_eq_zero w p (S.starProjection_apply_mem w)
      rw [inner_sub_left] at hh
      change inner ℝ w p - inner ℝ p p = 0 at hh
      rw [real_inner_self_eq_norm_sq] at hh
      calc
        inner ℝ p w = inner ℝ w p := real_inner_comm _ _
        _ = ‖p‖ ^ 2 := sub_eq_zero.mp hh
    have hpair : ‖p‖ ^ 2 = ∑ i, a i * inner ℝ (u i) w := by
      rw [← hpw, ← ha, sum_inner]
      simp only [real_inner_smul_left]
    have hp : ‖p‖ ≤ 2 * ∑ i, |inner ℝ (u i) w| := by
      have hh : ‖p‖ ^ 2 ≤ 2 * ‖p‖ * ∑ i, |inner ℝ (u i) w| := by
        calc
          _ = ∑ i, a i * inner ℝ (u i) w := hpair
          _ ≤ ∑ i, |a i| * |inner ℝ (u i) w| := by
            apply sum_le_sum
            intro i _
            simpa only [abs_mul] using le_abs_self (a i * inner ℝ (u i) w)
          _ ≤ ∑ i, (2 * ‖p‖) * |inner ℝ (u i) w| := by
            exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hai i) (abs_nonneg _)
          _ = _ := (mul_sum _ _ _).symm
      nlinarith [norm_nonneg p]
    exact hp.trans (le_add_of_nonneg_right (by positivity))
  · have hp : ‖p‖ ≤ ‖w‖ := S.norm_starProjection_apply_le w
    have hh := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hsmall)) (norm_nonneg w)
    nlinarith

end Submodule
