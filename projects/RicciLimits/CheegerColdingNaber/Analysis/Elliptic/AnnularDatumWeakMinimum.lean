/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.AnnularDatumWeakMaximum
import CheegerColdingNaber.Analysis.Sobolev.NoncompactH1ThresholdEnergy
import CheegerColdingNaber.Analysis.Elliptic.AnnularWeakMaximum

/-! A weak maximum principle on the actual noncompact annular H1 space. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Nonnegative actual datum and nonnegative weak energy force the affine
annular H1 solution to be nonnegative almost everywhere. -/
theorem annular_datum_ae_nonneg_of_weak_energy
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (d : SmoothCcTensorH1 g 0 0) (u : annularTensorH1Space g o)
    (hi : ∀ x ∈ riemannianBallOf g o 1, 0 ≤ TensorRSField.scalar0 d.toCcTensor.toSection x)
    (ho : ∀ x ∉ riemannianBallOf g o 2, 0 ≤ TensorRSField.scalar0 d.toCcTensor.toSection x)
    (hweak : ∀ v : annularTensorH1Space g o,
      (∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ tensorH1ScalarLpNoncompact g v x) →
      0 ≤ ⟪tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 d + u),
        tensorCovGradL2Compl g 0 0 v⟫_ℝ) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 d + u) x := by
  have heq : smoothToTensorH1Compl g 0 0 (-d) + (-(u : TensorH1Compl g 0 0)) =
      -(smoothToTensorH1Compl g 0 0 d + u) := by rw [map_neg, neg_add]
  have hneg := annular_datum_ae_le_of_weak_energy g hg hn o hRic (-d) (-u)
    (le_refl (0 : ℝ)) (by
      intro x hx
      simpa only [SmoothCcTensorH1.toCcTensor_neg, SmoothCcTensor.toSection_neg,
        TensorRSField.scalar0_neg, Pi.neg_apply, neg_nonpos] using hi x hx) (by
      intro x hx
      simpa only [SmoothCcTensorH1.toCcTensor_neg, SmoothCcTensor.toSection_neg,
        TensorRSField.scalar0_neg, Pi.neg_apply, neg_nonpos] using ho x hx) (by
      intro v hv
      change ⟪tensorCovGradL2Compl g 0 0
        (smoothToTensorH1Compl g 0 0 (-d) + (-(u : TensorH1Compl g 0 0))),
        tensorCovGradL2Compl g 0 0 v⟫_ℝ ≤ 0
      rw [heq, map_neg, inner_neg_left]
      exact neg_nonpos.mpr (hweak v hv))
  change ∀ᵐ x ∂riemannianVolumeMeasure I M g,
    tensorH1ScalarLpNoncompact g
      (smoothToTensorH1Compl g 0 0 (-d) + (-(u : TensorH1Compl g 0 0))) x ≤ 0 at hneg
  rw [heq, map_neg] at hneg
  filter_upwards [hneg, Lp.coeFn_neg
    (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 d + u))] with x hx he
  rw [he] at hx
  exact neg_nonpos.mp hx
end DifferentialGeometry
