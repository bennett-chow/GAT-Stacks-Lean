/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.SublinearLaplacianVariationMeanOscillation
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Comparison.OriginalBallReferenceMean

/-! Sublinear almost-harmonic functions have vanishing local normalized gradient energy. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The same actual fixed-radius reference mean works on every original
observation ball for locally Lipschitz data with sublinear growth and vanishing
local Laplacian variation. The actual gradient energy also tends to zero.
No convergence of the reference means is assumed. -/
theorem tendsto_gradient_and_reference_mean_error_zero_of_sublinear_laplacian_variation
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, BoundarylessManifold I (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle I (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (q : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hqzero : Tendsto q atTop (𝓝 0))
    (A : ℝ → ℝ) (hA : ∀ R, 0 < R → 0 ≤ A R)
    (hsub : Tendsto (fun R => A R / R) atTop (𝓝 0))
    (f : ∀ i, M i → ℝ)
    (hgeom : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      (∃ y : M i, 8 * R ≤ (riemannianEDistOf (g i) (o i) y).toReal) ∧
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (36 * R))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q i ^ 2))) ∧
      (∃ L : ℝ≥0, ∀ x ∈ riemannianBallOf (g i) (o i) (8 * R),
        ∀ y ∈ riemannianBallOf (g i) (o i) (8 * R),
        edist (f i x) (f i y) ≤ (L : ℝ≥0∞) * riemannianEDistOf (g i) x y) ∧
      ∀ x ∈ riemannianBallOf (g i) (o i) (8 * R), |f i x| ≤ A R) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∀ (σ : ℝ → ∀ i, SignedMeasure (M i)),
    (∀ R i, IsFiniteMeasure (σ R i).variation) →
    (∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      ∀ φ : C^∞⟮I, M i; ℝ⟯, HasCompactSupport (φ : M i → ℝ) →
        tsupport (φ : M i → ℝ) ⊆ riemannianBallOf (g i) (o i) (4 * R) →
        (∫ x, f i x * ΔG (g i) φ x ∂riemannianVolumeMeasure I (M i) (g i)) =
          ∫ᵛ x, φ x ∂<•σ R i) →
    (∀ R : ℝ, 0 < R → Tendsto (fun i =>
      (σ R i).variation.real (riemannianBallOf (g i) (o i) (4 * R)) /
        (riemannianVolumeMeasure I (M i) (g i)).real
          (riemannianBallOf (g i) (o i) (4 * R))) atTop (𝓝 0)) →
    ∀ b : ℝ, 0 < b → ∀ r : ℝ, 0 < r →
      Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (normGradSqFun (g i) (f i) x)
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r])
        atTop (𝓝 0) ∧
      Tendsto (fun i => ∫⁻ x, ‖f i x - ∫ y, f i y
          ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) b]‖ₑ ^ 2
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r])
        atTop (𝓝 0) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro σ hσfin hσ hLap b hb r hr
  refine ⟨tendsto_lintegral_cond_gradient_zero_of_sublinear_laplacian_variation
    M g hg o hn q hq hqzero A hA hsub f hgeom σ hσfin hσ hLap r hr, ?_⟩
  let κ : ℕ → ℝ := fun i => ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q i ^ 2
  have hκ : Tendsto κ atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (hqzero.pow 2).const_mul (((Module.finrank ℝ E - 1 : ℕ) : ℝ))
  have hlocal : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R) (-κ i) ∧
      ContinuousOn (f i) (riemannianBallOf (g i) (o i) R) := by
    intro R hR
    filter_upwards [hgeom R hR] with i hi
    constructor
    · intro x hx v
      have hh := hi.2.1 x
        (riemannianBallOf_mono (g i) (o i) (by linarith : R ≤ 36 * R) hx) v
      simpa only [κ, mul_neg] using hh
    · obtain ⟨L, hfL⟩ := hi.2.2.1
      have hU : IsOpen (riemannianBallOf (g i) (o i) (8 * R)) :=
        isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
      obtain ⟨F, hF, heq, _⟩ := exists_intrinsic_lipschitz_extension_eq_grad_on (g i) hU hfL
      apply (Analysis.Sobolev.IntrinsicLp.intrinsic_lip_cont (g i) hF).continuousOn.congr
      intro x hx
      exact heq (riemannianBallOf_mono (g i) (o i) (by linarith : R ≤ 8 * R) hx)
  exact tendsto_ball_square_error_about_reference_mean_zero M g hg o hn κ hκ f hlocal
    (tendsto_lintegral_cond_mean_square_oscillation_zero_of_sublinear_laplacian_variation
      M g hg o hn q hq hqzero A hA hsub f hgeom σ hσfin hσ hLap) b hb r hr
end DifferentialGeometry
