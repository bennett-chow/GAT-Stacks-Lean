/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularTestCoercivity
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactScalarGradientEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactTensorH1Norm
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactScalarTensorLp

/-! Actual annular coercivity in the canonical tensor H1 completion. -/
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

/-- Compact scalar tensor tests have the actual annular energy bound. -/
theorem exists_annular_tensor_test_coercivity
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 0),
      Function.support (TensorRSField.scalar0 S.toSection) ⊆ riemannianBallOf g o 2 →
      EqOn (TensorRSField.scalar0 S.toSection) (fun _ => 0) (riemannianBallOf g o 1) →
      ‖S‖ ^ 2 ≤ C * ‖covGrad g 0 0 S‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_annular_test_energy_coercivity g hg hn o hRic
  refine ⟨C, hC, ?_⟩
  intro S hS2 hS1
  have hcs : HasCompactSupport (TensorRSField.scalar0 S.toSection) := by
    apply HasCompactSupport.of_support_subset_isCompact S.hasCompactSupport
    intro x hx
    apply subset_tsupport S.toFun
    rw [Function.mem_support] at hx ⊢
    intro hz
    apply hx
    unfold TensorRSField.scalar0 TensorRSField.rs0 Tensor0SField.toScalarField
    change (S.toFun x) (ContinuousMultilinearMap.constOfIsEmpty ℝ
      (fun _ : Fin 0 => E) (1 : ℝ)) Fin.elim0 = 0
    rw [hz]
    rfl
  have hs : ‖S‖ ^ 2 = ∫ x, (TensorRSField.scalar0 S.toSection x) ^ 2
      ∂riemannianVolumeMeasure I M g := by
    rw [← real_inner_self_eq_norm_sq, SmoothCcTensor.inner_eq_integral_scalar0_mul]
    simp only [pow_two]
  rw [hs, scalar_covGrad_norm_sq_energy_noncompact]
  exact hb (TensorRSField.scalar0_smooth S.toSection) hcs hS2 hS1

/-- The actual annular closure inside the canonical noncompact H1 completion
inherits coercivity. The constant precedes every completion element. -/
theorem exists_annular_tensor_h1_closure_coercivity
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ closure
      ((smoothToTensorH1Compl g 0 0) ''
        {S : SmoothCcTensorH1 g 0 0 |
          Function.support (TensorRSField.scalar0 S.toCcTensor.toSection) ⊆
            riemannianBallOf g o 2 ∧
          EqOn (TensorRSField.scalar0 S.toCcTensor.toSection)
            (fun _ => 0) (riemannianBallOf g o 1)}),
      ‖u‖ ^ 2 ≤ C * ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_annular_tensor_test_coercivity g hg hn o hRic
  refine ⟨C + 1, by positivity, ?_⟩
  have hclosed : IsClosed {u : TensorH1Compl g 0 0 |
      ‖u‖ ^ 2 ≤ (C + 1) * ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2} :=
    isClosed_le (continuous_norm.pow 2)
      (continuous_const.mul ((tensorCovGradL2Compl g 0 0).continuous.norm.pow 2))
  apply closure_minimal ?_ hclosed
  rintro u ⟨S, ⟨hS2, hS1⟩, rfl⟩
  change ‖smoothToTensorH1Compl g 0 0 S‖ ^ 2 ≤
    (C + 1) * ‖tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 S)‖ ^ 2
  rw [tensorH1Compl_norm_sq_components_noncompact,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe]
  simp only [UniformSpace.Completion.norm_coe]
  have h := hb S.toCcTensor hS2 hS1
  nlinarith
end DifferentialGeometry
