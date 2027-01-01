/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.ScalarH10
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.LocalHarmonicDistribution
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.TensorH1GradientPairing

/-! Local harmonicity implies energy orthogonality to the actual H1_0 closure. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
  Geometry.Operator Geometry.Connection Integral.DivergenceTheorem Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- If an actual H1 representative is smooth and harmonic on an open domain,
its canonical derivative is orthogonal to every H1_0 perturbation there.
The scalar representative is identified only on that same domain. -/
theorem tensorH1_energy_orthogonal_scalarH10_of_harmonic
    (g : SmoothRiemannianMetric I M) (u : TensorH1Compl g 0 0)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g f x = 0)
    (hrep : (tensorH1ScalarLpNoncompact g u : M → ℝ)
      =ᵐ[(riemannianVolumeMeasure I M g).restrict U] f) :
    ∀ v ∈ scalarH10 g U,
      ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 v⟫_ℝ = 0 := by
  let μ := riemannianVolumeMeasure I M g
  have hlocal : ∀ᵐ x ∂μ, x ∈ U → tensorH1ScalarLpNoncompact g u x = f x :=
    (ae_restrict_iff' hU.measurableSet).mp hrep
  have htest (S : SmoothCcTensorH1 g 0 0) (hS : S ∈ smoothScalarTestsOn g U) :
      ⟪tensorCovGradL2Compl g 0 0 u,
        tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 S)⟫_ℝ = 0 := by
    let φ := TensorRSField.scalar0 S.toCcTensor.toSection
    have hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ := TensorRSField.scalar0_smooth S.toCcTensor.toSection
    have hφc : HasCompactSupport φ := SmoothCcTensor.hasCompactSupport_scalar0 g S.toCcTensor
    have hφU : tsupport φ ⊆ U := hS
    have hzero (x : M) (hx : x ∉ U) : laplacian (LeviCivita g) g φ x = 0 := by
      rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hφ.contMDiffAt contMDiffAt_const
        (notMem_tsupport_iff_eventuallyEq.mp (fun hh => hx (hφU hh))), laplacian_const]
    have hp := tensorH1_derivative_pairing_integration_by_parts g u S
    change ⟪tensorCovGradL2Compl g 0 0 u,
      tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 S)⟫_ℝ =
      -(∫ x, tensorH1ScalarLpNoncompact g u x * ΔG g ⟨φ, hφ⟩ x ∂μ) at hp
    simp_rw [← laplacian_levi_eq g hφ] at hp
    rw [hp]
    have heq : (∫ x, tensorH1ScalarLpNoncompact g u x * laplacian (LeviCivita g) g φ x ∂μ) =
        ∫ x, f x * laplacian (LeviCivita g) g φ x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hlocal] with x hx
      by_cases hxU : x ∈ U
      · rw [hx hxU]
      · rw [hzero x hxU, mul_zero, mul_zero]
    rw [heq, (integrable_mul_laplacian_test_and_eq_zero_of_harmonic
      g hU hf hharm hφ hφc hφU).2, neg_zero]
  have hclosed : IsClosed {v : TensorH1Compl g 0 0 |
      ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 v⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner (tensorCovGradL2Compl g 0 0).continuous) continuous_const
  intro v hv
  have hsub := closure_minimal (s := (smoothToTensorH1Compl g 0 0) ''
    (smoothScalarTestsOn g U : Set (SmoothCcTensorH1 g 0 0)))
    (fun _ ⟨S, hS, hSv⟩ => hSv ▸ htest S hS) hclosed
  exact hsub hv
end DifferentialGeometry
