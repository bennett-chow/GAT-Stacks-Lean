/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Star.Unitary

/-! # Compactness of the full real orthogonal matrix group

The metric is the inherited Euclidean operator-norm metric. Compactness includes
both determinant components and the zero-dimensional case.
-/

open scoped Matrix.Norms.L2Operator
namespace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The full orthogonal group is compact in its existing matrix topology. -/
theorem isCompact_orthogonalGroup : IsCompact (orthogonalGroup n ℝ : Set (Matrix n n ℝ)) := by
  apply Metric.isCompact_of_isClosed_isBounded (isClosed_unitary (R := Matrix n n ℝ))
  apply (show Bornology.IsBounded (Metric.closedBall (0 : Matrix n n ℝ) 1) from
    Metric.isBounded_closedBall).subset
  intro U hU
  rw [Metric.mem_closedBall, dist_zero_right]
  have hn : ‖U‖ = ‖(1 : Matrix n n ℝ)‖ := by
    simpa only [mul_one] using CStarRing.norm_coe_unitary_mul
      (⟨U, hU⟩ : unitary (Matrix n n ℝ)) (1 : Matrix n n ℝ)
  rw [hn]
  by_cases h : Nonempty n
  · let := h
    exact le_of_eq (norm_one (α := Matrix n n ℝ))
  · let : IsEmpty n := not_nonempty_iff.mp h
    simp only [Subsingleton.elim (1 : Matrix n n ℝ) 0, norm_zero, zero_le_one]

/-- Compactness as a typeclass on the existing orthogonal-group subtype. -/
instance orthogonalGroup_compactSpace : CompactSpace (orthogonalGroup n ℝ) :=
  isCompact_iff_compactSpace.mp isCompact_orthogonalGroup

end Matrix
