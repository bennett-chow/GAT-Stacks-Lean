/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularTensorVariational
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.TensorH1GradientPairing

/-! Actual finite-energy weak Poisson solutions on geometric annuli. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Tensor0SBundle Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
open Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual scalar representatives and intrinsic gradients solve the annular weak
Poisson equation. The weak sign is minus Laplacian equal to the forcing. -/
theorem exists_annular_weak_poisson
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [T2Space (TangentBundle I M)] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ∃ (u : annularTensorH1Space g o) (G : ∀ x : M, TangentSpace I x),
      HasWeakRiemannianGradLp g (tensorH1ScalarLpNoncompact g u) G ∧
      MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
        (riemannianVolumeMeasure I M g) ∧
      ∀ f : compactlySupportedSmoothFunctions I M,
        Function.support (f.val : M → ℝ) ⊆ riemannianBallOf g o 2 →
        EqOn (f.val : M → ℝ) (fun _ => 0) (riemannianBallOf g o 1) →
        (∫ x, g.inner x (G x) (gradFun g f.val x) ∂riemannianVolumeMeasure I M g) =
          ∫ x, F x * f.val x ∂riemannianVolumeMeasure I M g := by
  obtain ⟨u, hu, _⟩ := exists_unique_annular_tensor_variational g hg hn o hRic F
  obtain ⟨G, hG, hGmem, _⟩ := tensorH1_exists_weak_gradient_noncompact g u
  refine ⟨u, G, hG, hGmem, ?_⟩
  intro f hs hz
  let T : SmoothCcTensorH1 g 0 0 := ⟨SmoothCcTensor.ofScalar g f⟩
  have hscalar : TensorRSField.scalar0 T.toCcTensor.toSection = f.val :=
    SmoothCcTensor.scalar0_ofScalar g f
  have hT : T ∈ annularTensorTests g o := by
    change Function.support (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆
      riemannianBallOf g o 2 ∧ EqOn (TensorRSField.scalar0 T.toCcTensor.toSection)
        (fun _ => 0) (riemannianBallOf g o 1)
    rw [hscalar]
    exact ⟨hs, hz⟩
  let v : annularTensorH1Space g o :=
    ⟨smoothToTensorH1Compl g 0 0 T, Submodule.le_topologicalClosure _ ⟨T, hT, rfl⟩⟩
  have hv := hu v
  change ⟪tensorCovGradL2Compl g 0 0 u,
    tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ = _ at hv
  rw [tensorH1_derivative_pairing_eq_weak_gradient g u hG T, hscalar] at hv
  refine hv.trans ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  have ha : (tensorH1ScalarLpNoncompact g v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      (f.val : M → ℝ) := by
    dsimp only [v]
    rw [tensorH1ScalarLpNoncompact_smooth]
    filter_upwards [MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g T.toCcTensor 2)] with x hx
    rw [hx, hscalar]
  filter_upwards [ha] with x hx
  rw [hx]
  exact mul_comm _ _
end DifferentialGeometry
