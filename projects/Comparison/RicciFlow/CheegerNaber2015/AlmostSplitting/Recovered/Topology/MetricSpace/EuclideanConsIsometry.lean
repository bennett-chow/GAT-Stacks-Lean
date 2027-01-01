/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.L2Product
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! The actual head-and-tail Euclidean product identification. -/
noncomputable section
open scoped BigOperators

/-- Prepending the real factor gives the canonical next-dimensional Euclidean
space, with the Euclidean product metric. -/
def euclideanConsIsometry (k : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin k)) ≃ᵢ EuclideanSpace ℝ (Fin (k + 1)) where
  toFun z := WithLp.toLp 2 (Fin.cons z.fst z.snd.ofLp)
  invFun v := WithLp.toLp 2 (v 0, WithLp.toLp 2 (fun j => v j.succ))
  left_inv z := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · rfl
    · apply (WithLp.equiv 2 _).injective
      funext j
      rfl
  right_inv v := by
    apply (WithLp.equiv 2 _).injective
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ, WithLp.prod_dist_sq_eq_of_L2,
      EuclideanSpace.dist_sq_eq]
    rfl
