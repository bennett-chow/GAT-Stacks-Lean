/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.SublinearLaplacianVariationGradientLimit

/-! Sublinear almost-harmonic functions have vanishing local normalized gradient energy. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The actual nonnegative conditional gradient integrals vanish under
sublinear growth and vanishing normalized local Laplacian variation. Genuine
local gradient integrability justifies the real-to-nonnegative conversion. -/
theorem tendsto_lintegral_cond_gradient_zero_of_sublinear_laplacian_variation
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
    ∀ r : ℝ, 0 < r → Tendsto (fun i =>
      ∫⁻ x, ENNReal.ofReal (normGradSqFun (g i) (f i) x)
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r])
          atTop (𝓝 0) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro σ hσfin hσ hLap r hr
  let μ (i : ℕ) := riemannianVolumeMeasure I (M i) (g i)
  obtain ⟨hint, hreal⟩ :=
    tendsto_normalized_gradient_energy_zero_of_sublinear_laplacian_variation
      M g hg o hn q hq hqzero A hA hsub f hgeom σ hσfin hσ hLap r hr
  have hcond : Tendsto (fun i => ∫ x, normGradSqFun (g i) (f i) x
      ∂(μ i)[|riemannianBallOf (g i) (o i) r]) atTop (𝓝 0) := by
    simpa only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
      smul_eq_mul, Measure.real, div_eq_mul_inv, mul_comm] using hreal
  have hout := ENNReal.tendsto_ofReal hcond
  simp only [ENNReal.ofReal_zero] at hout
  apply hout.congr'
  filter_upwards [hint] with i hi
  have hic : Integrable (normGradSqFun (g i) (f i))
      (μ i)[|riemannianBallOf (g i) (o i) r] := by
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hi.to_average
  exact ofReal_integral_eq_lintegral_ofReal hic
    (Eventually.of_forall (normGradSqFun_nonneg (g i) (f i)))
end DifferentialGeometry
