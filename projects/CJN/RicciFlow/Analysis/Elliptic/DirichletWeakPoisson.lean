/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.DirichletVariational
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.TensorH1GradientPairing

/-! Actual weak gradients and Poisson equations for the Dirichlet solution. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Analysis.Sobolev.IntrinsicLp
open Tensor0SBundle Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A canonical zero-boundary solution has an actual intrinsic weak gradient,
the genuine weak Poisson equation and quantitative L2 bounds. -/
theorem exists_dirichlet_weak_poisson
    (g : SmoothRiemannianMetric I M) (Ω : Set M) {CP : ℝ} (hCP : 0 ≤ CP)
    (hP : ∀ S : SmoothCcTensorH1 g 0 0, S ∈ smoothScalarTestsOn g Ω →
      ‖S.toCcTensor‖ ^ 2 ≤ CP * ‖covGrad g 0 0 S.toCcTensor‖ ^ 2)
    (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ∃ (u : scalarH10 g Ω) (G : ∀ x : M, TangentSpace I x),
      HasWeakRiemannianGradLp g (tensorH1ScalarLpNoncompact g u) G ∧
      MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
        (riemannianVolumeMeasure I M g) ∧
      ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 ≤ CP * ‖F‖ ^ 2 ∧
      ‖tensorH1ScalarLpNoncompact g u‖ ^ 2 ≤ CP ^ 2 * ‖F‖ ^ 2 ∧
      ∀ f : compactlySupportedSmoothFunctions I M,
        tsupport (f.val : M → ℝ) ⊆ Ω →
        (∫ x, g.inner x (G x) (gradFun g f.val x) ∂riemannianVolumeMeasure I M g) =
          ∫ x, F x * f.val x ∂riemannianVolumeMeasure I M g := by
  obtain ⟨u, hu, _⟩ := exists_unique_dirichlet_variational g Ω hCP hP F
  obtain ⟨G, hG, hGmem, _⟩ := tensorH1_exists_weak_gradient_noncompact g u
  obtain ⟨he, hl⟩ := dirichlet_variational_energy_bounds g Ω hCP hP F u hu
  refine ⟨u, G, hG, hGmem, he, hl, ?_⟩
  intro f hs
  let T : SmoothCcTensorH1 g 0 0 := ⟨SmoothCcTensor.ofScalar g f⟩
  have hscalar : TensorRSField.scalar0 T.toCcTensor.toSection = f.val :=
    SmoothCcTensor.scalar0_ofScalar g f
  have hT : T ∈ smoothScalarTestsOn g Ω := by
    change tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ Ω
    rwa [hscalar]
  let v : scalarH10 g Ω :=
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

end RicciFlow.Analysis.Elliptic
