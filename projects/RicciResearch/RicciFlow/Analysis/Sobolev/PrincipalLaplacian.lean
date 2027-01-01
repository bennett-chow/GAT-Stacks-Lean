/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovariantPrincipalPart
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Commutation.CovariantDivergence
import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.FaithfulH1Embedding
import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Operator.Equation

/-!
# Identification of the principal part with the spectral Laplacian

When the trace metric is the background metric, the constructed principal
operator is exactly the spectral Laplacian used in maximal regularity. The
identity first holds on actual smooth tensors and then on the entire Sobolev
space by density. It does not require a choice of eigenbasis from the caller.
-/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.DeTurck DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- The spectral Laplacian acts on the actual smooth covariant tensor core
as the rough connection Laplacian, at every real Sobolev order. -/
theorem tensorScaleLaplacian_covariant_core
    (g : SmoothRiemannianMetric I M) (p : ℕ) (a : ℝ) (T : SmoothCcTensor g 0 p) :
    tensorScaleLaplacian (g := g) (r := 0) (s := p) a (ccTensorToHs g p (a + 2) T) =
      ccTensorToHs g p a (rawTensorConnLapSmooth g 0 p T) := by
  apply TensorHs.ext
  funext i
  rw [tensorScaleLaplacian_coeff, ccTensorToHs_coeff, ccTensorToHs_coeff,
    rawLap_coeff g p (tensorResolventL2_isCompactOperator g 0 p) T i]

/-- Tracing the background Hessian with the background metric gives the
same operator as the spectral Laplacian on the whole Sobolev space. -/
theorem covariantPrincipalPartHs_self (g : SmoothRiemannianMetric I M) (p n : ℕ) :
    covariantPrincipalPartHs g g p n =
      tensorScaleLaplacian (g := g) (r := 0) (s := p) (n : ℝ) := by
  apply ContinuousLinearMap.ext
  intro u
  refine (ccToHsLin_dense g p (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)).induction_on u ?_ ?_
  · exact isClosed_eq (covariantPrincipalPartHs g g p n).continuous
      (tensorScaleLaplacian (g := g) (r := 0) (s := p) (n : ℝ)).continuous
  intro T
  simp only [ccToHsLin_apply, covariantPrincipalPartHs_apply_ccTensorToHs,
    tensorScaleLaplacian_covariant_core]
  rw [rawTensorConnLapSmooth_eq_operatorFieldApplication_cometricDoubleTrace_of_rank]
  rfl

end RicciFlow.Analysis.Sobolev
