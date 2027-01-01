/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.TensorH1GradientPairing
import DifferentialGeometry.Analysis.Elliptic.WeakLaplacian

/-! Local distributional Laplacian bounds in the canonical scalar H1 pairing. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Integral.DivergenceTheorem Integral.L2
open Tensor0SBundle Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A local distributional upper Laplacian bound gives the lower canonical
H1 energy bound for every nonnegative compact smooth test. The H1 representative
need only agree with the distributional function inside the test domain. -/
theorem tensorH1_energy_ge_of_local_distributional_laplacian
    (g : SmoothRiemannianMetric I M) {f b : M → ℝ} {U : Set M}
    (h : IsLaplacianLEDistributionalOn g f b U) (u : TensorH1Compl g 0 0)
    (hu : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∈ U → tensorH1ScalarLpNoncompact g u x = f x)
    (T : SmoothCcTensorH1 g 0 0)
    (hTs : tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ U)
    (hT0 : ∀ x, 0 ≤ TensorRSField.scalar0 T.toCcTensor.toSection x) :
    -(∫ x, b x * TensorRSField.scalar0 T.toCcTensor.toSection x
      ∂riemannianVolumeMeasure I M g) ≤
      ⟪tensorCovGradL2Compl g 0 0 u,
        tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ := by
  let φ : C^∞⟮I, M; ℝ⟯ := ⟨TensorRSField.scalar0 T.toCcTensor.toSection,
    TensorRSField.scalar0_smooth T.toCcTensor.toSection⟩
  have hφc : φ ∈ compactlySupportedSmoothFunctions I M :=
    SmoothCcTensor.hasCompactSupport_scalar0 g T.toCcTensor
  have htest := neg_le_neg (h.test_le φ hφc hTs hT0)
  rw [tensorH1_derivative_pairing_integration_by_parts]
  have heq : (∫ x, tensorH1ScalarLpNoncompact g u x *
      divergenceG g (gradG g φ) x ∂riemannianVolumeMeasure I M g) =
      ∫ x, f x * ΔG g φ x ∂riemannianVolumeMeasure I M g := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hxU : x ∈ U
    · rw [hx hxU]
      rfl
    · have hnot : x ∉ tsupport (φ : M → ℝ) := fun hs => hxU (hTs hs)
      have hz : ΔG g φ x = 0 := by
        have he : (φ : M → ℝ) =ᶠ[𝓝 x] (fun _ : M => (0 : ℝ)) :=
          notMem_tsupport_iff_eventuallyEq.mp hnot
        have heqφ : (⟨(φ : M → ℝ), φ.contMDiff⟩ : C^∞⟮I, M; ℝ⟯) = φ := by
          apply ContMDiffMap.ext
          intro y
          rfl
        rw [← heqφ, Δ_g_congr_of_eventuallyEq g φ.contMDiff contMDiff_const he]
        exact Δ_g_const g 0 x
      change tensorH1ScalarLpNoncompact g u x * ΔG g φ x = f x * ΔG g φ x
      rw [hz, mul_zero, mul_zero]
  change -(∫ x, b x * φ x ∂riemannianVolumeMeasure I M g) ≤
    -(∫ x, tensorH1ScalarLpNoncompact g u x * divergenceG g (gradG g φ) x
      ∂riemannianVolumeMeasure I M g)
  rw [heq]
  exact htest
end DifferentialGeometry
