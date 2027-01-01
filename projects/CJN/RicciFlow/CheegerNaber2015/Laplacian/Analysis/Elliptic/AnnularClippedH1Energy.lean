/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularClippedUpperTests
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.CompactLipschitzH1
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz

/-! Actual compact-test comparison of Lipschitz barriers with affine annular solutions. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual clipped exponential has a genuine H1 lift with its strictly
negative energy bound against every nonnegative compact annular test. -/
theorem exists_annular_clipped_exponential_h1_energy
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    let A := 3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1
    let δ := A * Real.exp (-A * 2) / (Real.exp (-A) - Real.exp (-A * 2))
    ∃ v : TensorH1Compl g 0 0,
      (tensorH1ScalarLpNoncompact g v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
        annularClippedExponential g o ∧
      ∀ T : SmoothCcTensorH1 g 0 0,
        tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆
          {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2} →
        (∀ x, 0 ≤ TensorRSField.scalar0 T.toCcTensor.toSection x) →
        ⟪tensorCovGradL2Compl g 0 0 v,
          tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ ≤
          -δ * ∫ x, TensorRSField.scalar0 T.toCcTensor.toSection x
            ∂riemannianVolumeMeasure I M g := by
  obtain ⟨hbc, ⟨L, hL⟩, _⟩ := annular_clipped_exponential_properties g hg o
  obtain ⟨v, hv⟩ := exists_tensorH1_of_compact_lipschitz g hL hbc
  have hd : Continuous (fun x => (riemannianEDistOf g o x).toReal) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o x)).comp
      (continuous_riemannianEDist g o).continuousAt
  refine ⟨v, hv, ?_⟩
  intro T hTs hT0
  apply tensorH1_energy_le_of_lipschitz_upper_tests g hL hbc v hv
    (isOpen_Ioo.preimage hd) ?_ T hTs hT0
  intro x hx ψ hψ hmax
  simpa only [neg_neg] using
    annular_clipped_exponential_upper_tests g hg o hRic x hx ψ hψ hmax
end DifferentialGeometry
