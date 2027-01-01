/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovariantHeatOperator
import RicciFlow.Geometry.Operator.CovariantCoreApplication
import RicciFlow.Analysis.Sobolev.CovariantCoreL2

/-! Geometric interpretation of the connection heat operator with potential
on the actual smooth covariant-tensor core. -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- On actual smooth covariant tensors, the Sobolev operator is precisely
the rough Laplacian plus pointwise application of the smooth potential. -/
theorem covariantHeatHs_compactCovariantTensor (q g : SmoothRiemannianMetric I M)
    (s n : ℕ) (V : TensorRSField (I := I) (M := M) ∞ s s)
    (A : Tensor0SField (I := I) (M := M) ∞ s) :
    covariantHeatHs q g s n V
        (ccTensorToHs q s ((n + 2 : ℕ) : ℝ) (compactCovariantTensor q A)) =
      ccTensorToHs q s (n : ℝ)
        (compactCovariantTensor q (roughLap0SField g A + tensorRSFieldApplyInput ∞ V A)) := by
  rw [covariantHeatHs_eq_principal_add_lower, tensorHsInclusion_ccTensorToHs,
    tensorHsInclusion_ccTensorToHs, covariantHeatLowerOrderHs, _root_.add_apply,
    ContinuousLinearMap.comp_apply, tensorHsInclusion_ccTensorToHs,
    appHs_apply_ccTensorToHs, operatorFieldApply_compactCovariantTensor,
    ← add_assoc, roughLaplacian_sobolev_decomposition, ← ccTensorToHs_add]
  congr 1
  exact ((compactTensorToCovariantEquiv q s).symm.map_add _ _).symm

end RicciFlow.Analysis.Sobolev
