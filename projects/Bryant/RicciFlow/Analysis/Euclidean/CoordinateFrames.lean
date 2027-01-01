/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin

/-! # Orthonormal splittings along the individual Euclidean coordinate axes -/
noncomputable section
open WithLp
namespace RicciFlow.Analysis.Euclidean
variable {n : ℕ}
private abbrev CoordSpace (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Arrange all coordinates other than i in increasing order in the first factor,
and use i as the last, longitudinal factor. -/
def coordinateFrame (i : Fin (n + 1)) : CoordSpace (n + 1) ≃ₗᵢ[ℝ] WithLp 2 (CoordSpace n × ℝ) where
  toFun x := toLp 2 (toLp 2 (fun a => x (i.succAbove a)),x i)
  invFun p := toLp 2 (i.insertNth p.snd (fun a => p.fst a))
  left_inv x := by
    apply PiLp.ext
    intro k
    change i.insertNth (α := fun _ => ℝ) (x i) (i.removeNth (fun a => x a)) k = x k
    rw [Fin.insertNth_removeNth,Function.update_eq_self]
  right_inv p := by
    apply (WithLp.equiv 2 _).injective
    ext a
    · exact i.insertNth_apply_succAbove (α := fun _ => ℝ) p.snd (fun k => p.fst k) a
    · exact i.insertNth_apply_same (α := fun _ => ℝ) p.snd (fun k => p.fst k)
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    ext <;> rfl
  map_smul' r x := by
    apply (WithLp.equiv 2 _).injective
    ext <;> rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    change (∑ a : Fin n, ‖x (i.succAbove a)‖^2) + ‖x i‖^2 = ∑ a, ‖x a‖^2
    exact (add_comm _ _).trans (Fin.sum_univ_succAbove (fun a => ‖x a‖^2) i).symm

/-- Canonical Euclidean point that takes its first k coordinates from y and the others from x. -/
def splice (k : ℕ) (x y : CoordSpace n) : CoordSpace n :=
  toLp 2 (fun i => if (i : ℕ) < k then y i else x i)

theorem splice_zero (x y : CoordSpace n) : splice 0 x y = x := by
  ext i
  simp [splice]

theorem splice_full (x y : CoordSpace n) : splice n x y = y := by
  ext i
  simp [splice]

end RicciFlow.Analysis.Euclidean
