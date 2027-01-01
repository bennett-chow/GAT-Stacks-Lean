/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.DirichletEnergy
import RicciFlow.MeasureTheory.CompactIndicator
import RicciFlow.Geometry.Operator.LocalAffineJets
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! Correcting a smooth potential to an exact constant-Laplacian function. -/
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

/-- An actual smooth potential admits an exact constant-Laplacian correction.
The error represents an element of the canonical H1_0 domain space and has
actual scalar and gradient energy bounded by its Laplacian defect. -/
theorem exists_poisson_correction
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) {Ω : Set M} (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) {CP : ℝ} (hCP : 0 ≤ CP)
    (hP : ∀ S : SmoothCcTensorH1 g 0 0, S ∈ smoothScalarTestsOn g Ω →
      ‖S.toCcTensor‖ ^ 2 ≤ CP * ‖covGrad g 0 0 S.toCcTensor‖ ^ 2)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (a : ℝ) :
    ∃ (u : scalarH10 g Ω) (h : M → ℝ),
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h Ω ∧
      (fun x => h x - f x) =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
      (∀ x ∈ Ω, laplacian (Geometry.Connection.LeviCivita g) g h x = a) ∧
      IntegrableOn (normGradSqFun g (fun x => h x - f x)) Ω (riemannianVolumeMeasure I M g) ∧
      Integrable (fun x => (h x - f x) ^ 2) (riemannianVolumeMeasure I M g) ∧
      (∫ x in Ω, normGradSqFun g (fun y => h y - f y) x ∂riemannianVolumeMeasure I M g) ≤
        CP * ∫ x in Ω, (laplacian (Geometry.Connection.LeviCivita g) g f x - a) ^ 2
          ∂riemannianVolumeMeasure I M g ∧
      (∫ x in Ω, (h x - f x) ^ 2 ∂riemannianVolumeMeasure I M g) ≤
        CP ^ 2 * ∫ x in Ω, (laplacian (Geometry.Connection.LeviCivita g) g f x - a) ^ 2
          ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let F₀ := fun x => laplacian (Geometry.Connection.LeviCivita g) g f x - a
  let F := Ω.indicator F₀
  have hF₀ : ContMDiff I 𝓘(ℝ, ℝ) ∞ F₀ :=
    (contMDiff_laplacian_leviCivita g hf).sub contMDiff_const
  have hF : MemLp F 2 μ := hF₀.continuous.memLp_indicator_of_subset_compact
    hΩ.measurableSet hΩc subset_closure 2
  have hFs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F Ω := hF₀.contMDiffOn.congr
    (fun x hx => indicator_of_mem hx F₀)
  obtain ⟨u, w, hws, hwu, hwpde, hgi, hwi, hge, hwe⟩ :=
    exists_smooth_dirichlet_poisson_energy g hΩ hCP hP hF hFs
  have hnorm : ‖hF.toLp F‖ ^ 2 = ∫ x in Ω, F₀ x ^ 2 ∂μ :=
    norm_toLp_indicator_sq hΩ.measurableSet hF
  rw [hnorm] at hge hwe
  let h := fun x => f x + w x
  have herr : (fun x => h x - f x) = w := by funext x; dsimp only [h]; ring
  have herrpoint (x : M) : h x - f x = w x := congrFun herr x
  refine ⟨u, h, hf.contMDiffOn.add hws, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [herr]
  · intro x hx
    have hadd := RicciFlow.Geometry.Operator.laplacian_affine_two_on g 1 1 0 hΩ
      hf.contMDiffOn hws hx
    simp only [one_mul, add_zero] at hadd
    change laplacian (Geometry.Connection.LeviCivita g) g (fun x => f x + w x) x = a
    rw [hadd, hwpde x hx]
    dsimp only [F, F₀]
    rw [indicator_of_mem hx]
    ring
  · rwa [herr]
  · simpa only [herr, herrpoint] using hwi
  · simpa only [herr, herrpoint] using hge
  · simpa only [herr, herrpoint] using hwe

end RicciFlow.Analysis.Elliptic
