/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovectorEvaluation

/-! Operator-norm regularity of directional point evaluation on covector
Sobolev spaces, with the Sobolev order recording the derivative loss. -/

noncomputable section
open Set Bundle DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- Evaluation of a Sobolev covector against a fixed smooth tangent field
is Cn in the point, in operator norm, above the Sobolev embedding threshold. -/
theorem covectorHsEvaluation_contMDiff (g : SmoothRiemannianMetric I M) (n : ℕ)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiff I 𝓘(ℝ, TensorHs g 0 1
      ((Module.finrank ℝ E / 2 + 1 + n + 1 : ℕ) : ℝ) →L[ℝ] ℝ) n
      (covectorHsEvaluation g (Module.finrank ℝ E / 2 + 1 + n + 1) (by omega) X) := by
  exact (scalarHsEvaluation_contMDiff g n).clm_comp contMDiff_const

end RicciFlow.Analysis
