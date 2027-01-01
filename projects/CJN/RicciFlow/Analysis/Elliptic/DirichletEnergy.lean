/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.DirichletSmoothPoisson
import RicciFlow.Analysis.Elliptic.DirichletPoincare
import RicciFlow.Analysis.Sobolev.ScalarH1RepresentativeEnergy
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.BallTestCoercivity

/-! Genuine smooth Dirichlet solutions with actual scalar and gradient energy bounds. -/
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

/-- The actual smooth solution has the scalar and classical-gradient energy
bounds, and represents an element of the standard zero-boundary completion. -/
theorem exists_smooth_dirichlet_poisson_energy
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) {Ω : Set M} (hΩ : IsOpen Ω)
    {CP : ℝ} (hCP : 0 ≤ CP)
    (hP : ∀ S : SmoothCcTensorH1 g 0 0, S ∈ smoothScalarTestsOn g Ω →
      ‖S.toCcTensor‖ ^ 2 ≤ CP * ‖covGrad g 0 0 S.toCcTensor‖ ^ 2)
    {F : M → ℝ} (hF : MemLp F 2 (riemannianVolumeMeasure I M g))
    (hFs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F Ω) :
    ∃ (u : scalarH10 g Ω) (w : M → ℝ),
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ w Ω ∧
      w =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
      (∀ x ∈ Ω, laplacian (Geometry.Connection.LeviCivita g) g w x = -F x) ∧
      IntegrableOn (normGradSqFun g w) Ω (riemannianVolumeMeasure I M g) ∧
      Integrable (fun x => w x ^ 2) (riemannianVolumeMeasure I M g) ∧
      (∫ x in Ω, normGradSqFun g w x ∂riemannianVolumeMeasure I M g) ≤ CP * ‖hF.toLp F‖ ^ 2 ∧
      (∫ x in Ω, w x ^ 2 ∂riemannianVolumeMeasure I M g) ≤ CP ^ 2 * ‖hF.toLp F‖ ^ 2 := by
  obtain ⟨u, w, hws, hwu, hwpde, he, hl⟩ :=
    exists_smooth_dirichlet_poisson g hΩ hCP hP hF hFs
  obtain ⟨hgi, hge⟩ := RicciFlow.Analysis.Sobolev.scalarH1_representative_gradient_energy
    g u hΩ (hws.of_le (by simp)) hwu
  obtain ⟨hwi, hwe⟩ := RicciFlow.Analysis.Sobolev.scalarH1_representative_scalar_energy g u Ω hwu
  exact ⟨u, w, hws, hwu, hwpde, hgi, hwi, hge.trans he, hwe.trans hl⟩

/-- Complete Ricci-controlled balls with an exterior anchor admit a single
finite Poisson energy constant before the choice of forcing. No boundary
regularity of the metric sphere is assumed or asserted. -/
theorem exists_ball_dirichlet_poisson_energy_constant
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [T2Space (TangentBundle I M)] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o y : M) {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q)
    (hy : 2 * R ≤ (riemannianEDistOf g o y).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (9 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ F : M → ℝ,
      ∀ hF : MemLp F 2 (riemannianVolumeMeasure I M g),
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F (riemannianBallOf g o R) →
      ∃ (u : scalarH10 g (riemannianBallOf g o R)) (w : M → ℝ),
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ w (riemannianBallOf g o R) ∧
        w =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
        (∀ x ∈ riemannianBallOf g o R,
          laplacian (Geometry.Connection.LeviCivita g) g w x = -F x) ∧
        IntegrableOn (normGradSqFun g w) (riemannianBallOf g o R)
          (riemannianVolumeMeasure I M g) ∧
        Integrable (fun x => w x ^ 2) (riemannianVolumeMeasure I M g) ∧
        (∫ x in riemannianBallOf g o R, normGradSqFun g w x
          ∂riemannianVolumeMeasure I M g) ≤ CP * ‖hF.toLp F‖ ^ 2 ∧
        (∫ x in riemannianBallOf g o R, w x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
          CP ^ 2 * ‖hF.toLp F‖ ^ 2 := by
  obtain ⟨CP, hCP, htest⟩ := exists_ball_test_energy_coercivity g hg hn o y hR hq hy hRic
  refine ⟨CP, hCP, fun F hF hFs => ?_⟩
  exact exists_smooth_dirichlet_poisson_energy g
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const) hCP
    (dirichlet_test_bound_of_scalar_energy g (riemannianBallOf g o R) htest) hF hFs

end RicciFlow.Analysis.Elliptic
