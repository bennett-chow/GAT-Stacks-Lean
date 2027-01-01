/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.BallTestCoercivity
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.ScalarH10
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.TensorH1GradientPairing
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactScalarGradientEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactTensorH1Norm
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactScalarTensorLp

/-! Ball coercivity in the standard compact-test H1 closure. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Tensor0SBundle Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The standard H1_0 space of a ball inherits energy coercivity from an actual
exterior anchor and local Ricci comparison. The constant precedes all elements
of the completed space. -/
theorem exists_ball_scalarH10_coercivity
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o y : M) {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q)
    (hy : 2 * R ≤ (riemannianEDistOf g o y).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (9 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ scalarH10 g (riemannianBallOf g o R),
      ‖u‖ ^ 2 ≤ C * ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_ball_test_energy_coercivity g hg hn o y hR hq hy hRic
  refine ⟨C + 1, by positivity, ?_⟩
  have hclosed : IsClosed {u : TensorH1Compl g 0 0 |
      ‖u‖ ^ 2 ≤ (C + 1) * ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2} :=
    isClosed_le (continuous_norm.pow 2)
      (continuous_const.mul ((tensorCovGradL2Compl g 0 0).continuous.norm.pow 2))
  apply closure_minimal ?_ hclosed
  rintro u ⟨S, hS, rfl⟩
  change ‖smoothToTensorH1Compl g 0 0 S‖ ^ 2 ≤
    (C + 1) * ‖tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 S)‖ ^ 2
  rw [tensorH1Compl_norm_sq_components_noncompact,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe]
  simp only [UniformSpace.Completion.norm_coe]
  have hcs := SmoothCcTensor.hasCompactSupport_scalar0 g S.toCcTensor
  have hs : ‖S.toCcTensor‖ ^ 2 = ∫ x, (TensorRSField.scalar0 S.toCcTensor.toSection x) ^ 2
      ∂riemannianVolumeMeasure I M g := by
    rw [← real_inner_self_eq_norm_sq, SmoothCcTensor.inner_eq_integral_scalar0_mul]
    simp only [pow_two]
  have htest := hb (TensorRSField.scalar0_smooth S.toCcTensor.toSection) hcs
    ((subset_tsupport _).trans hS)
  rw [← hs, ← scalar_covGrad_norm_sq_energy_noncompact] at htest
  nlinarith
end DifferentialGeometry
