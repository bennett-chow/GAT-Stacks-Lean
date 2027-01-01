/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularSmoothDatum
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.TensorH1GradientPairing

/-! Actual finite-energy weak Poisson solutions on geometric annuli. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Tensor0SBundle Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
open Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [BoundarylessManifold I M] in
/-- The Laplacian of actual compact smooth scalar data is square integrable
without any finite-total-volume hypothesis. -/
theorem memLp_laplacian_compact_smooth (g : SmoothRiemannianMetric I M)
    (f : compactlySupportedSmoothFunctions I M) :
    MemLp (laplacian (Geometry.Connection.LeviCivita g) g f.val) 2
      (riemannianVolumeMeasure I M g) := by
  let : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hX := hasCompactSupport_grad_g g f.val f.property
  have hcont := (Integral.DivergenceTheorem.divergence_g_contMDiff g (gradG g f.val)).continuous
  have hm : MemLp (Integral.DivergenceTheorem.divergenceG g (gradG g f.val)) 2
      (riemannianVolumeMeasure I M g) :=
    hcont.memLp_of_hasCompactSupport
        (Integral.DivergenceTheorem.hasCompactSupport_divergence_g g hX)
  have heq : laplacian (Geometry.Connection.LeviCivita g) g f.val = ΔG g f.val := by
    ext x
    exact laplacian_levi_eq g f.val.contMDiff x
  rw [heq]
  exact hm

/-- The completed derivative pairing of actual compact scalar data is exactly
the negative L2 pairing with its geometric Laplacian, for every H1 test. -/
theorem tensorH1_compact_scalar_energy (g : SmoothRiemannianMetric I M)
    (f : compactlySupportedSmoothFunctions I M) (v : TensorH1Compl g 0 0) :
    ⟪tensorCovGradL2Compl g 0 0
      (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g f⟩),
      tensorCovGradL2Compl g 0 0 v⟫_ℝ =
      -⟪(memLp_laplacian_compact_smooth g f).toLp
        (laplacian (Geometry.Connection.LeviCivita g) g f.val),
        tensorH1ScalarLpNoncompact g v⟫_ℝ := by
  rw [real_inner_comm, tensorH1_derivative_pairing_integration_by_parts, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (memLp_laplacian_compact_smooth g f)] with x hx
  rw [hx]
  have hscalar : TensorRSField.scalar0 (SmoothCcTensor.ofScalar g f).toSection = f.val :=
    SmoothCcTensor.scalar0_ofScalar g f
  simp only [hscalar]
  change tensorH1ScalarLpNoncompact g v x * ΔG g f.val x =
    tensorH1ScalarLpNoncompact g v x * laplacian (Geometry.Connection.LeviCivita g) g f.val x
  rw [laplacian_levi_eq g f.val.contMDiff x]
  rfl
end DifferentialGeometry
