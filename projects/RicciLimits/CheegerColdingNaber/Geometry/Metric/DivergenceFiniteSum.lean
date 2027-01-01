/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! Finite sums of actual differentiable tangent sections commute with divergence. -/
noncomputable section
namespace DifferentialGeometry.Geometry.Operator
open Bundle Manifold
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Divergence commutes with a finite sum of actual tangent sections that are
manifold differentiable at the point. -/
theorem divergence_finset_sum
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {κ : Type*} (s : Finset κ) (V : κ → (x : M) → TangentSpace I x) {x : M}
    (hV : ∀ a ∈ s, MDiffAt (T% (V a)) x) :
    divergence cov (fun y => ∑ a ∈ s, V a y) x = ∑ a ∈ s, divergence cov (V a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact divergence_zero cov x
  | @insert a s ha ih =>
    have hs : MDiffAt (T% fun y => ∑ b ∈ s, V b y) x :=
      MDifferentiableAt.sum_section (fun b hb => hV b (Finset.mem_insert_of_mem hb))
    simp only [Finset.sum_insert ha]
    rw [show (fun y => V a y + ∑ b ∈ s, V b y) =
      V a + (fun y => ∑ b ∈ s, V b y) from rfl]
    rw [divergence_add cov inferInstance (hV a (Finset.mem_insert_self a s)) hs,
      ih (fun b hb => hV b (Finset.mem_insert_of_mem hb))]
end DifferentialGeometry.Geometry.Operator
