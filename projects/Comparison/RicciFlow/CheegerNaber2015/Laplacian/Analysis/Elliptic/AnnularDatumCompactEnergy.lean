/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularDatumVariational
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.CompactScalarH1Energy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularTensorZeroRegions
import DifferentialGeometry.Analysis.Integration.Lp.Compact
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! Annular Poisson solutions with an actual smooth prescribed datum. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
open Analysis.Sobolev.IntrinsicLp Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The retained affine variational equation is the exact constant Poisson
energy identity on every actual compact smooth test in the open annulus. -/
theorem annular_datum_compact_test_energy
    (g : SmoothRiemannianMetric I M) (o : M)
    (d : compactlySupportedSmoothFunctions I M) (δ : ℝ) (u : annularTensorH1Space g o)
    (he : ∀ w : annularTensorH1Space g o,
      ⟪tensorCovGradL2Compl g 0 0
        (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g d⟩ + u),
        tensorCovGradL2Compl g 0 0 w⟫_ℝ =
        ∫ x, ({y | (riemannianEDistOf g o y).toReal ∈ Ioo 1 2}.indicator
          (fun y => laplacian (Geometry.Connection.LeviCivita g) g d.val y - δ) x -
            laplacian (Geometry.Connection.LeviCivita g) g d.val x) *
          tensorH1ScalarLpNoncompact g w x ∂riemannianVolumeMeasure I M g)
    (T : SmoothCcTensorH1 g 0 0)
    (hTs : tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆
      {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2}) :
    ⟪tensorCovGradL2Compl g 0 0
      (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g d⟩ + u),
      tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ =
      -δ * ∫ x, TensorRSField.scalar0 T.toCcTensor.toSection x
        ∂riemannianVolumeMeasure I M g := by
  have hT : T ∈ annularTensorTests g o := by
    constructor
    · intro x hx
      have hh := hTs (subset_tsupport _ hx)
      exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g o x)).mpr hh.2
    · intro x hx
      by_contra hnz
      have hh := hTs (subset_tsupport _ hnz)
      exact (not_lt_of_ge hh.1.le) (ENNReal.toReal_lt_of_lt_ofReal hx)
  let w : annularTensorH1Space g o := ⟨smoothToTensorH1Compl g 0 0 T,
    Submodule.le_topologicalClosure _ ⟨T, hT, rfl⟩⟩
  have hw : (tensorH1ScalarLpNoncompact g w : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      TensorRSField.scalar0 T.toCcTensor.toSection := by
    change (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 T) : M → ℝ) =ᵐ[_] _
    rw [tensorH1ScalarLpNoncompact_smooth]
    exact MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g T.toCcTensor 2)
  change ⟪_, tensorCovGradL2Compl g 0 0 w⟫_ℝ = _
  rw [he w, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  rw [hx]
  by_cases hxA : (riemannianEDistOf g o x).toReal ∈ Ioo 1 2
  · rw [indicator_of_mem (show x ∈ {y | (riemannianEDistOf g o y).toReal ∈ Ioo 1 2}
      from hxA)]
    ring
  · have hz : TensorRSField.scalar0 T.toCcTensor.toSection x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hh => hxA (hTs hh))
    rw [hz, mul_zero, mul_zero]
end DifferentialGeometry
