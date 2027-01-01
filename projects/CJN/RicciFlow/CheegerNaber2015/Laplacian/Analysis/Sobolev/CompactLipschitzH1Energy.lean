/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.CompactLipschitzH1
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

/-- The energy of an actual H1 lift of a compact Lipschitz function is its
intrinsic gradient pairing against every compact smooth scalar tensor test. -/
theorem tensorH1_compact_lipschitz_energy [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f) (v : TensorH1Compl g 0 0)
    (hv : (tensorH1ScalarLpNoncompact g v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f)
    (T : SmoothCcTensorH1 g 0 0) :
    ⟪tensorCovGradL2Compl g 0 0 v,
      tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ =
      ∫ x, g.inner x (gradFun g f x)
        (gradFun g (TensorRSField.scalar0 T.toCcTensor.toSection) x)
        ∂riemannianVolumeMeasure I M g := by
  rw [tensorH1_derivative_pairing_integration_by_parts]
  have hh := integral_inner_gradFun_eq_neg_integral_lipschitz_test_laplacian g
    (TensorRSField.scalar0_smooth T.toCcTensor.toSection) hf hc
  rw [hh.2]
  congr 1
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [hx]
  rfl
end DifferentialGeometry
