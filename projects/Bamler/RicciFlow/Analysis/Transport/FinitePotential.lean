/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Tactic.Linarith

/-!
# Finite transport potentials

The truncated-distance c-transform is an actual bounded 1-Lipschitz function.
It dominates any feasible first potential and is bounded above by the negative
second potential at the atoms. This is a dependency for transport duality;
finite-dimensional separation and strong duality are separate obligations.
-/

open Set
open scoped NNReal
namespace FiniteTransport
/-- The finite c-transform for distance truncated at R. -/
noncomputable def potential {X ι : Type*} [PseudoMetricSpace X]
    (a : ι → X) (β : ι → ℝ) (R : ℝ≥0) (x : X) : ℝ :=
  ⨅ i, min (dist x (a i)) (R : ℝ) - β i

/-- Each atom bounds the finite c-transform from above. -/
theorem potential_le {X ι : Type*} [PseudoMetricSpace X] [Finite ι]
    (a : ι → X) (β : ι → ℝ) (R : ℝ≥0) (x : X) (i : ι) :
    potential a β R x ≤ min (dist x (a i)) (R : ℝ) - β i :=
  ciInf_le (Finite.bddBelow_range _) i

/-- The finite c-transform is 1-Lipschitz in the original metric. -/
theorem potential_lipschitz {X ι : Type*} [PseudoMetricSpace X] [Finite ι] [Nonempty ι]
    (a : ι → X) (β : ι → ℝ) (R : ℝ≥0) :
    LipschitzWith 1 (potential a β R) := by
  apply LipschitzWith.of_le_add
  intro x y
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro i
  rw [sub_le_iff_le_add]
  have hi : min (dist x (a i)) (R : ℝ) ≤
      min (dist y (a i)) (R : ℝ) + dist x y := by
    simpa using ((LipschitzWith.dist_left (a i)).min_const (R : ℝ)).le_add_mul x y
  exact (potential_le a β R x i).trans (by linarith)

/-- Truncation bounds the oscillation of the c-transform by R. -/
theorem potential_oscillation {X ι : Type*} [PseudoMetricSpace X]
    [Finite ι] [Nonempty ι] (a : ι → X) (β : ι → ℝ) (R : ℝ≥0) (x y : X) :
    potential a β R x ≤ potential a β R y + R := by
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro i
  rw [sub_le_iff_le_add]
  have hx := min_le_right (dist x (a i)) (R : ℝ)
  have hy : 0 ≤ min (dist y (a i)) (R : ℝ) := le_min dist_nonneg R.coe_nonneg
  exact (potential_le a β R x i).trans (by linarith)

/-- A feasible first potential is bounded above by the c-transform. -/
theorem le_potential_of_feasible {X ι : Type*} [PseudoMetricSpace X]
    [Nonempty ι] (a : ι → X) (β : ι → ℝ) (R : ℝ≥0)
    (α : X → ℝ) (h : ∀ x i, α x + β i ≤ min (dist x (a i)) (R : ℝ)) (x : X) :
    α x ≤ potential a β R x :=
  le_ciInf (fun i => by have := h x i; linarith)

/-- At each atom, the c-transform is bounded above by the negative second potential. -/
theorem potential_at_atom {X ι : Type*} [PseudoMetricSpace X]
    [Finite ι] (a : ι → X) (β : ι → ℝ) (R : ℝ≥0) (i : ι) :
    potential a β R (a i) + β i ≤ 0 := by
  have h := potential_le a β R (a i) i
  simp only [dist_self, min_eq_left R.coe_nonneg, zero_sub] at h
  linarith

/-- The actual bounded continuous c-transform, with oscillation bound R. -/
noncomputable def boundedPotential {X ι : Type*} [PseudoMetricSpace X]
    [Finite ι] [Nonempty ι] (a : ι → X) (β : ι → ℝ) (R : ℝ≥0) :
    BoundedContinuousFunction X ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨potential a β R, (potential_lipschitz a β R).continuous⟩
    R (by
      intro x y
      change dist (potential a β R x) (potential a β R y) ≤ R
      rw [Real.dist_eq, abs_sub_le_iff]
      constructor
      · have := potential_oscillation a β R x y; linarith
      · have := potential_oscillation a β R y x; linarith)
/-- The bounded continuous constructor evaluates to the finite c-transform. -/
@[simp] theorem boundedPotential_apply {X ι : Type*} [PseudoMetricSpace X]
    [Finite ι] [Nonempty ι] (a : ι → X) (β : ι → ℝ) (R : ℝ≥0) (x : X) :
    boundedPotential a β R x = potential a β R x := rfl

/-- The bounded continuous c-transform is an admissible 1-Lipschitz test. -/
theorem boundedPotential_lipschitz {X ι : Type*} [PseudoMetricSpace X]
    [Finite ι] [Nonempty ι] (a : ι → X) (β : ι → ℝ) (R : ℝ≥0) :
    LipschitzWith 1 (boundedPotential a β R) :=
  potential_lipschitz a β R

end FiniteTransport
