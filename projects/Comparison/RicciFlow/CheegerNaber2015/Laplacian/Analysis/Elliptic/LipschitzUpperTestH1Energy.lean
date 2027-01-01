/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.CompactLipschitzH1Energy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalManifoldViscosity
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.LipschitzGreen
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.TensorH1GradientPairing
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.LpNormalCompositionLimit
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lipschitz.Basic
import DifferentialGeometry.Analysis.Calculus.Manifold.LipschitzApproximation
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.ScalarGradientLp

/-! Normal contractions on the full noncompact scalar tensor H1 completion. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
open Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local viscosity upper tests for a compact Lipschitz representative give
an actual H1 energy inequality for every compact smooth test in the open domain. -/
theorem tensorH1_energy_le_of_lipschitz_upper_tests [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {L : ℝ≥0} {D : ℝ}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f) (v : TensorH1Compl g 0 0)
    (hv : (tensorH1ScalarLpNoncompact g v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f)
    {U : Set M} (hU : IsOpen U)
    (hupper : ∀ x ∈ U, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ) ∞ ψ x →
      IsLocalMax (fun y => f y - ψ y) x →
        -D ≤ laplacian (Geometry.Connection.LeviCivita g) g ψ x)
    (T : SmoothCcTensorH1 g 0 0)
    (hTs : tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ U)
    (hT0 : ∀ x, 0 ≤ TensorRSField.scalar0 T.toCcTensor.toSection x) :
    ⟪tensorCovGradL2Compl g 0 0 v,
      tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ ≤
      D * ∫ x, TensorRSField.scalar0 T.toCcTensor.toSection x
        ∂riemannianVolumeMeasure I M g := by
  rw [tensorH1_compact_lipschitz_energy g hf hc v hv T]
  exact (integral_inner_gradFun_le_of_upper_tests_on g hf hU hupper
    (TensorRSField.scalar0_smooth T.toCcTensor.toSection)
    (SmoothCcTensor.hasCompactSupport_scalar0 g T.toCcTensor) hT0 hTs).2
end DifferentialGeometry
