/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A graph over a base ball need not lie in the ambient ball

For every positive constant height below one, a point of the graph over the open
base unit interval lies outside the Euclidean unit ball. Thus the equality in
Chow--Jiang--Naber, Chapter2, `d:graphical_regularity`, received-2026-10-23,
requires clipping the graph. This concerns the domain convention, not the
existence of local graphical parametrizations.
-/
noncomputable section
namespace Counterexample

/-- Arbitrarily small constant normal displacement still sends some points of
the base unit ball outside the ambient Euclidean unit ball. -/
theorem constant_graph_not_contained_in_unit_ball {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ x : ℝ, |x| < 1 ∧
      1 < ‖(WithLp.toLp 2 ![x, a] : EuclideanSpace ℝ (Fin 2))‖ := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hs : 0 ≤ 1 - a ^ 2 / 2 := by nlinarith
  refine ⟨Real.sqrt (1 - a ^ 2 / 2), ?_, ?_⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith)
  · have hnorm :
        ‖(WithLp.toLp 2 ![Real.sqrt (1 - a ^ 2 / 2), a] :
          EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 + a ^ 2 / 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs]
      ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.sqrt (1 - a ^ 2 / 2), a] :
      EuclideanSpace ℝ (Fin 2))]

end Counterexample
