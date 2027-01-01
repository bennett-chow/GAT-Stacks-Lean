/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ProfileStep

/-! # A finite elliptic mesh at all parameters

Use the same two inductive estimates at every node. No regularity
of the central solution, matching of shortened times, or uniform
bound on the number of time steps is required.
-/

open Set

namespace MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] {n : ℕ}
  {ψ u : X → ℝ → ℝ} {R L η : ℝ} {H : X → ℝ}

/-- There is one finite trajectory between the given profiles.
The length is allowed to depend on the entire mesh. -/
def IsProfileMesh (Y : Type*) (n : ℕ) (R : ℝ) (ψ u : X → ℝ → ℝ) : Prop :=
  ∃ (V : ℕ → X → ℝ → ℝ) (N : ℕ), V 0 = ψ ∧ V N = u ∧
    ∀ j < N, HasProfileStep Y n R (V j) (V (j + 1))

/-- The linear part of the upper support cancels at the first node.
The two bounds then pass to the last node without loss. -/
theorem IsProfileMesh.bounds [OpensMeasurableSpace X] (mesh : IsProfileMesh Y n R ψ u)
    (lip : ∀ x, ∀ r ∈ Icc (-R) R, |ψ x r - ψ x 0| ≤ L * |r|)
    (support : ∀ x, ∀ r ∈ Icc (-R) R,
      ψ x r ≤ ψ x 0 + r * H x + (1 + η) * r ^ 2 / 4)
    {d : ℝ} (hd : 0 < d) (small : d ≤ R) :
    (∀ x, ∀ r ∈ Icc (-R) R, |u x r - u x 0| ≤ L * |r|) ∧
      ∀ x, u x d + u x (-d) - 2 * u x 0 ≤ (1 + η) * d ^ 2 / 2 := by
  obtain ⟨V, N, start, last, steps⟩ := mesh
  have pass (j : ℕ) (hj : j ≤ N) :
      (∀ x, ∀ r ∈ Icc (-R) R, |V j x r - V j x 0| ≤ L * |r|) ∧
        ∀ x, V j x d + V j x (-d) - 2 * V j x 0 ≤ (1 + η) * d ^ 2 / 2 := by
    induction j with
    | zero =>
      rw [start]
      refine ⟨lip, fun x => ?_⟩
      linarith [support x d ⟨by linarith, small⟩,
        support x (-d) ⟨neg_le_neg small, by linarith⟩]
    | succ j ih =>
      have prev := ih (Nat.le_of_succ_le hj)
      exact (steps j hj).pass hd small prev.1 prev.2
  rw [← last]
  exact pass N le_rfl

end MeasureTheory
