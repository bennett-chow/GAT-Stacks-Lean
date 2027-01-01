/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.OneFormRepresentations

/-! Actual covectors vanish on a zero-dimensional manifold. -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A covector on a zero-dimensional tangent space is the zero covector. -/
theorem covector_eq_zero_of_finrank_eq_zero
    (h : Module.finrank ℝ E = 0) {x : M} (A : Tensor0SSpace 1 I x) : A = 0 := by
  let : Subsingleton E := Module.finrank_zero_iff.mp h
  let : Subsingleton (TangentSpace I x) := ‹Subsingleton E›
  apply tensor0SSpace_ext
  intro slots
  have he : slots = fun _ => (0 : TangentSpace I x) := by
    funext i
    exact Subsingleton.elim _ _
  rw [he]
  change cotangentToCLM A 0 = 0
  exact map_zero _

/-- Every smooth one-form on a zero-dimensional manifold is zero. -/
theorem covectorField_eq_zero_of_finrank_eq_zero
    (h : Module.finrank ℝ E = 0)
    (A : Tensor0SField (I := I) (M := M) ∞ 1) : A = 0 := by
  apply ContMDiffSection.ext
  intro x
  exact covector_eq_zero_of_finrank_eq_zero h (A x)

end RicciFlow.Geometry.Manifold
