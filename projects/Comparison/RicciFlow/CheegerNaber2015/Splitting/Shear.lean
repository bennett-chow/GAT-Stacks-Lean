/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Splitting.Euclidean
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.Tuple.Reflection

/-!
# A linear splitting map distinguishing two gradient norms

In four dimensions the three rows eᵢ + (2/5)e₄ have Gram error 4/25.
In the direction (1,1,1,6/5) the squared stretch factor equals 37/25.
-/

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open Manifold
namespace DifferentialGeometry
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A genuine rank-three componentwise splitting on a flat unit ball can stretch
a direction by strictly more than one plus its splitting tolerance. -/
theorem exists_componentSplitting_exceeding_euclidean_directional_bound :
    ∃ (u : Fin 3 → EuclideanSpace ℝ (Fin 4) → ℝ)
      (w : EuclideanSpace ℝ (Fin 4)),
      IsComponentSplittingOnBall euclideanMetric u 0 1 (1 / 5) ∧
        (1 + 1 / 5 : ℝ) * ‖w‖ <
          ‖WithLp.toLp 2 (fun a => fderiv ℝ (u a) 0 w)‖ := by
  let v : Fin 3 → E4 := ![!₂[1, 0, 0, 2 / 5], !₂[0, 1, 0, 2 / 5], !₂[0, 0, 1, 2 / 5]]
  let w : E4 := !₂[1, 1, 1, 6 / 5]
  refine ⟨fun a => inner ℝ (v a), w, ?_, ?_⟩
  · apply isComponentSplittingOnBall_euclidean_of_gram v 0 (by norm_num) (by norm_num)
    · intro a
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
      rw [EuclideanSpace.real_norm_sq_eq]
      fin_cases a <;> norm_num [v, Fin.sum_univ_succ]
    · intro a b
      fin_cases a <;> fin_cases b <;>
        norm_num [v, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  · have hder (a : Fin 3) : fderiv ℝ (inner ℝ (v a)) 0 w = ⟪v a, w⟫_ℝ :=
      congrArg (fun L : E4 →L[ℝ] ℝ => L w) (innerSL ℝ (v a)).fderiv
    apply (sq_lt_sq₀ (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    norm_num [v, w, hder, PiLp.inner_apply, Fin.sum_univ_succ]

end DifferentialGeometry
