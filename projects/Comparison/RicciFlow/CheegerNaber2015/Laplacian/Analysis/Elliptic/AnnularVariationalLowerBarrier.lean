/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularLipschitzDatumComparison
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularClippedH1Energy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularDatumCompactEnergy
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
  [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual exponential lower barrier bounds the affine annular
variational solution. No continuous boundary representative is assumed. -/
theorem annular_clipped_exponential_le_variational_datum
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (d : compactlySupportedSmoothFunctions I M)
    (hi : (d.val : M → ℝ) =ᶠ[𝓝ˢ (riemannianClosedBallOf g o 1)] 1)
    (ho : tsupport (d.val : M → ℝ) ⊆ riemannianBallOf g o 2)
    (δ : ℝ)
    (hδ : δ ≤ (3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) *
      Real.exp (-(3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) * 2) /
        (Real.exp (-(3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1)) -
          Real.exp (-(3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) * 2)))
    (u : annularTensorH1Space g o)
    (he : ∀ w : annularTensorH1Space g o,
      ⟪tensorCovGradL2Compl g 0 0
        (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g d⟩ + u),
        tensorCovGradL2Compl g 0 0 w⟫_ℝ =
        ∫ x, ({y | (riemannianEDistOf g o y).toReal ∈ Ioo 1 2}.indicator
          (fun y => laplacian (Geometry.Connection.LeviCivita g) g d.val y - δ) x -
            laplacian (Geometry.Connection.LeviCivita g) g d.val x) *
          tensorH1ScalarLpNoncompact g w x ∂riemannianVolumeMeasure I M g)
 :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      annularClippedExponential g o x ≤ d.val x + tensorH1ScalarLpNoncompact g u x := by
  have hRic2 : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) := by
    intro x hx
    exact hRic x (hx.trans_le (by norm_num : ENNReal.ofReal (2 : ℝ) ≤ ENNReal.ofReal 6))
  obtain ⟨v, hv, hve⟩ := exists_annular_clipped_exponential_h1_energy g hg o hRic2
  obtain ⟨hbc, ⟨L, hL⟩, _, hbi, hbo, _⟩ :=
    annular_clipped_exponential_properties g hg o
  apply annular_lipschitz_le_datum_of_compact_tests g hg hn o hRic hL hbc v hv d u
  · intro x hx
    rw [hbi x hx, (hi.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds]
    rfl
  · intro x hx
    rw [hbo x hx, image_eq_zero_of_notMem_tsupport (fun hh => hx (ho hh))]
  · intro T hTs hT0
    rw [annular_datum_compact_test_energy g o d δ u he T hTs]
    exact (hve T hTs hT0).trans
      (mul_le_mul_of_nonneg_right (neg_le_neg hδ) (integral_nonneg hT0))
end DifferentialGeometry
