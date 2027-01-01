import DifferentialGeometry.Topology.Simplex.Coordinates
import Mathlib.Analysis.Convex.StdSimplex

/-! Original integral model-simplex primitivity and positive Thom normalization. -/


set_option autoImplicit false
noncomputable section
open Convexity.StdSimplex
namespace DifferentialGeometry.Simplex

theorem map_succAbove_apply_pivot {n : ℕ} (i : Fin (n + 2))
    (p : coordinateSet ℝ (Fin (n + 1))) :
    (coordinateMap i.succAbove p).val i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove p i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Fin.succAbove_ne]


theorem map_succAbove_apply_image {n : ℕ} (i : Fin (n + 2))
    (p : coordinateSet ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    (coordinateMap i.succAbove p).val (i.succAbove j) = p.val j := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove p (i.succAbove j) = p.val j
  rw [FunOnFinite.linearMap_apply_apply]
  simp only [Fin.succAbove_right_inj, Finset.filter_eq', Finset.mem_univ,
    ite_true, Finset.sum_singleton]
  rfl

end DifferentialGeometry.Simplex
