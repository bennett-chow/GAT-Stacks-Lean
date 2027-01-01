/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.NoncompactSmoothPoisson
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.ScalarH10
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.TensorH1GradientPairing

/-! Smooth harmonic representatives of actual H1_0-orthogonal elements. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
open Geometry.Operator
open Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Orthogonality to the standard compact-test H1 closure gives a smooth harmonic
representative on the same open domain. The representative is identified with
the actual canonical scalar L2 function, not an auxiliary abstract solution. -/
theorem scalarH10_orthogonal_exists_smooth_harmonic
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    (u : TensorH1Compl g 0 0)
    (hu : ∀ v ∈ scalarH10 g U,
      ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 v⟫_ℝ = 0) :
    ∃ f : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ f U ∧
      f =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
      ∀ x ∈ U, laplacian (Geometry.Connection.LeviCivita g) g f x = 0 := by
  obtain ⟨G, hG, hGn, _⟩ := tensorH1_exists_weak_gradient_noncompact g u
  have hweak : ∀ φ : compactlySupportedSmoothFunctions I M,
      tsupport (φ.val : M → ℝ) ⊆ U →
      (∫ x, g.inner x (G x) (gradFun g φ.val x) ∂riemannianVolumeMeasure I M g) =
        ∫ x, (0 : ℝ) * φ.val x ∂riemannianVolumeMeasure I M g := by
    intro φ hφ
    let S : SmoothCcTensorH1 g 0 0 := ⟨SmoothCcTensor.ofScalar g φ⟩
    have hS : TensorRSField.scalar0 S.toCcTensor.toSection = φ.val :=
      SmoothCcTensor.scalar0_ofScalar g φ
    have hs := smooth_mem_scalarH10 g (U := U) (S := S) (by rw [hS]; exact hφ)
    have hh := hu (smoothToTensorH1Compl g 0 0 S) hs
    rw [tensorH1_derivative_pairing_eq_weak_gradient g u hG S, hS] at hh
    simpa only [zero_mul, integral_zero] using hh
  obtain ⟨f, hf, hfu, hflap⟩ := hG.exists_smooth_poisson_representative
    (Lp.memLp _) hGn (MemLp.zero : MemLp (fun _ : M => (0 : ℝ)) 2 _) hU contMDiffOn_const hweak
  refine ⟨f, hf, hfu, ?_⟩
  intro x hx
  simpa only [Pi.zero_apply, neg_zero] using hflap x hx
end DifferentialGeometry
