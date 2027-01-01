/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-! # Torsion vanishes in dimension at most one

This handles the low-dimensional torsion input directly, without invoking a
Sobolev exponent that requires dimension at least two. The result is for every
actual tangent connection; metric compatibility and a parallel frame are not
needed.
-/

noncomputable section
open Bundle
open scoped Manifold
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- Every tangent connection is torsion-free when the model dimension is at most one. -/
theorem torsion_eq_zero_of_finrank_le_one
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E ≤ 1) : D.torsion = 0 := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have hx : Module.finrank ℝ (TangentSpace I x) ≤ 1 := hdim
  obtain ⟨b, hb⟩ := finrank_le_one_iff.mp hx
  obtain ⟨a, rfl⟩ := hb v
  obtain ⟨c, rfl⟩ := hb w
  change D.torsion x (a • b) (c • b) = 0
  simp only [map_smul, smul_apply, torsion_self, smul_zero]

end CovariantDerivative
