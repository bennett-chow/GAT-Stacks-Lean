/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.HodgeMetricChange
import RicciFlow.Geometry.Operator.CovariantCoreInverse

/-! The complete Sobolev Hodge operator agrees with the actual
rough-minus-Ricci operator on smooth covariant one-forms. -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.DifferentialForm
open RicciFlow.Geometry.Hodge RicciFlow.Geometry.Operator RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- The Sobolev Hodge operator on the canonical lift of a smooth covector
is the canonical lift of its actual rough Laplacian minus Ricci action. -/
theorem hodgeOneFormHs_compactCovariantTensor
    (q g : SmoothRiemannianMetric I M) (n : ℕ)
    (A : Tensor0SField (I := I) (M := M) ∞ 1) :
    hodgeOneFormHs q g n
        (ccTensorToHs q 1 ((n + 2 : ℕ) : ℝ) (compactCovariantTensor q A)) =
      ccTensorToHs q 1 (n : ℝ)
        (compactCovariantTensor q (roughLap0SField g A - ricciCovectorField g A)) := by
  have h := hodgeOneFormHs_exterior q g n
    (ofCotangent (fun x => cotangentToCLM (A x)) (cotangentToCLM_contMDiff A))
  dsimp only at h
  simpa only [hodgeLaplacianOne_tensor_eq_rough_sub_ricciCovectorField,
    toMultilinear_ofCotangent_cotangentToCLM] using h

/-- The same core identity applies to every smooth compact representative,
using the inverse canonical conversion rather than an assumed identification. -/
theorem hodgeOneFormHs_ccTensorToHs
    (q g : SmoothRiemannianMetric I M) (n : ℕ) (T : SmoothCcTensor q 0 1) :
    hodgeOneFormHs q g n (ccTensorToHs q 1 ((n + 2 : ℕ) : ℝ) T) =
      ccTensorToHs q 1 (n : ℝ) (compactCovariantTensor q
        (roughLap0SField g (compactTensorToCovariant q T) -
          ricciCovectorField g (compactTensorToCovariant q T))) := by
  simpa only [compactCovariantTensor_compactTensorToCovariant] using
    hodgeOneFormHs_compactCovariantTensor q g n (compactTensorToCovariant q T)

end RicciFlow.Analysis.Sobolev
