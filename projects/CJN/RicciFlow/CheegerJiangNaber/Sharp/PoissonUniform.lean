/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.PoissonCorrection
import RicciFlow.CheegerJiangNaber.Sharp.DirichletTestUniform

/-! Uniform normalized error estimates for the actual ball Poisson correction. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace ProbabilityTheory
namespace CheegerJiangNaber
open DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Analysis.Sobolev.IntrinsicLp Geometry.Riemannian.BonnetMyers
open RicciFlow.Analysis.Elliptic
open Tensor0SBundle Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual corrected function has Delta h=2n and normalized scalar and
gradient error estimates with constants depending only on dimension and radius.
The geometric exterior anchor and curvature-scale restriction are explicit. -/
theorem exists_uniform_ball_poisson_correction [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R)
    (hscale : δ * (3 * R) ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (o y : M) (hy : 2 * R ≤ (riemannianEDistOf g o y).toReal)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ∃ (u : scalarH10 g (riemannianBallOf g o R)) (h : M → ℝ),
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g o R) ∧
      (fun x => h x - f x) =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
      (∀ x ∈ riemannianBallOf g o R,
        laplacian (Geometry.Connection.LeviCivita g) g h x = 2 * (Module.finrank ℝ E : ℝ)) ∧
      IntegrableOn (normGradSqFun g (fun x => h x - f x)) (riemannianBallOf g o R)
        (riemannianVolumeMeasure I M g) ∧
      Integrable (fun x => (h x - f x) ^ 2) (riemannianVolumeMeasure I M g) ∧
      (∫ x, normGradSqFun g (fun z => h z - f z) x
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) ≤
        ((Module.finrank ℝ E : ℝ) * dirichletPoincareConstant (Module.finrank ℝ E) * R ^ 2) *
          ∫ x, sharpPoissonEnergy g (Module.finrank ℝ E) δ f x
            ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R] ∧
      (∫ x, (h x - f x) ^ 2 ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) ≤
        ((Module.finrank ℝ E : ℝ) * dirichletPoincareConstant (Module.finrank ℝ E) ^ 2 * R ^ 4) *
          ∫ x, sharpPoissonEnergy g (Module.finrank ℝ E) δ f x
            ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R] := by
  let μ := riemannianVolumeMeasure I M g
  let Ω := riemannianBallOf g o R
  have hΩ : IsOpen Ω := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hsub : Ω ⊆ {x | riemannianEDistOf g o x ≤ ENNReal.ofReal R} := by
    intro x hx
    exact (show riemannianEDistOf g o x < ENNReal.ofReal R from hx).le
  have hΩc : IsCompact (closure Ω) := (hg.closedEBall_isCompact o R).of_isClosed_subset
    isClosed_closure (closure_minimal hsub
      (isClosed_le (continuous_riemannianEDist g o) continuous_const))
  have hCP : 0 ≤ dirichletPoincareConstant (Module.finrank ℝ E) * R ^ 2 :=
    mul_nonneg (dirichletPoincareConstant_pos _).le (sq_nonneg R)
  obtain ⟨u, h, hhs, hhu, hheq, hgi, hhi, hge, hhe⟩ :=
    exists_sharpEnergy_poisson_correction g (by omega) δ hRic hΩ hΩc hCP
      (uniform_ball_dirichlet_test_bound g hg hn hδ hR hscale hRic o y hy) hf
  refine ⟨u, h, hhs, hhu, hheq, hgi, hhi, ?_, ?_⟩
  · have hb := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr (show 0 ≤ μ.real Ω from
      measureReal_nonneg))
    simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
      smul_eq_mul]
    dsimp only [μ, Ω, Measure.real] at hb
    convert hb using 1
    ring
  · have hb := mul_le_mul_of_nonneg_left hhe (inv_nonneg.mpr (show 0 ≤ μ.real Ω from
      measureReal_nonneg))
    simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
      smul_eq_mul]
    dsimp only [μ, Ω, Measure.real] at hb
    convert hb using 1
    ring

end CheegerJiangNaber
