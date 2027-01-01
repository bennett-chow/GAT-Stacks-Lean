/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.PoissonCorrection
import RicciFlow.CheegerJiangNaber.Sharp.LaplacianForcing

/-! Actual Poisson correction controlled by the complete sharp potential energy. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace CheegerJiangNaber
open DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Analysis.Sobolev.IntrinsicLp Geometry.Riemannian.BonnetMyers
open RicciFlow.Analysis.Elliptic
open Tensor0SBundle Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Correct an actual smooth potential to Delta h=2n with zero-boundary
error. Both actual error energies are controlled by the full corrected sharp
energy of the input. The supplied test Poincare coefficient remains explicit. -/
theorem exists_sharpEnergy_poisson_correction
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (hn : 1 ≤ Module.finrank ℝ E) (δ : ℝ)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {Ω : Set M} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {CP : ℝ} (hCP : 0 ≤ CP)
    (hP : ∀ S : SmoothCcTensorH1 g 0 0, S ∈ smoothScalarTestsOn g Ω →
      ‖S.toCcTensor‖ ^ 2 ≤ CP * ‖covGrad g 0 0 S.toCcTensor‖ ^ 2)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ∃ (u : scalarH10 g Ω) (h : M → ℝ),
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h Ω ∧
      (fun x => h x - f x) =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
      (∀ x ∈ Ω, laplacian (Geometry.Connection.LeviCivita g) g h x =
        2 * (Module.finrank ℝ E : ℝ)) ∧
      IntegrableOn (normGradSqFun g (fun x => h x - f x)) Ω (riemannianVolumeMeasure I M g) ∧
      Integrable (fun x => (h x - f x) ^ 2) (riemannianVolumeMeasure I M g) ∧
      (∫ x in Ω, normGradSqFun g (fun y => h y - f y) x ∂riemannianVolumeMeasure I M g) ≤
        (CP * (Module.finrank ℝ E : ℝ)) *
          ∫ x in Ω, sharpPoissonEnergy g (Module.finrank ℝ E) δ f x
            ∂riemannianVolumeMeasure I M g ∧
      (∫ x in Ω, (h x - f x) ^ 2 ∂riemannianVolumeMeasure I M g) ≤
        (CP ^ 2 * (Module.finrank ℝ E : ℝ)) *
          ∫ x in Ω, sharpPoissonEnergy g (Module.finrank ℝ E) δ f x
            ∂riemannianVolumeMeasure I M g := by
  obtain ⟨u, h, hhs, hhu, hheq, hgi, hhi, hge, hhe⟩ :=
    exists_poisson_correction g hΩ hΩc hCP hP hf (2 * (Module.finrank ℝ E : ℝ))
  have hforce := integral_laplacianDefect_sq_le_sharpPoissonEnergy g hn δ hRic hf hΩc
  refine ⟨u, h, hhs, hhu, hheq, hgi, hhi, ?_, ?_⟩
  · have hb := hge.trans (mul_le_mul_of_nonneg_left hforce hCP)
    simpa only [mul_assoc] using hb
  · have hb := hhe.trans (mul_le_mul_of_nonneg_left hforce (sq_nonneg CP))
    simpa only [mul_assoc] using hb

end CheegerJiangNaber
