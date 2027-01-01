/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Vanishing gradient energy in dimension zero -/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- In dimension zero the gradient energy of every scalar function is zero.
No scalar regularity, compactness, connectedness or boundary assumption is needed. -/
theorem normGradSqFun_eq_zero_of_finrank_eq_zero
    (hn : Module.finrank ℝ E = 0) (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) : normGradSqFun g f x = 0 := by
  have ht : Module.finrank ℝ (TangentSpace I x) = 0 := hn
  let : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.mp ht
  have hg : gradFun (I := I) g f x = 0 := Subsingleton.elim _ _
  rw [normGradSqFun_def, hg]
  simp

end DifferentialGeometry.Geometry.Operator
