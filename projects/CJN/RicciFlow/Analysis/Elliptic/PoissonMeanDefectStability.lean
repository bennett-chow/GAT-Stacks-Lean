/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.PoissonDifferenceEnergy
import RicciFlow.Analysis.Elliptic.NormalizedInteriorEnergy
import RicciFlow.Analysis.Estimates.MeanScalarDefectStability

/-! Mean-defect normalization stability for actual local constant-Poisson corrections.
The PDE derives forcing integrability, and the buffer derives gradient
integrability and vanishing difference energy on the inner observation ball. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory
namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers DifferentialGeometry.Analysis
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Estimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For local constant-Poisson solutions compared with smooth inputs, uniform
scalar convergence and bounded input Laplacian averages force the actual interior
gradient error to vanish.  The equation supplies forcing integrability. -/
theorem tendsto_poisson_difference_halfBall_average_zero
    {ι : Type*} (N : ι → Type*)
    [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
    [∀ i, T2Space (TangentBundle I (N i))] [∀ i, SigmaCompactSpace (N i)]
    [∀ i, ConnectedSpace (N i)]
    (g : ∀ i, SmoothRiemannianMetric I (N i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (hn : 2 ≤ Module.finrank ℝ E)
    (o : ∀ i, N i) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (f h : ∀ i, N i → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf (g i) (o i) R))
    (c : ℝ) (hΔ : ∀ i x, x ∈ riemannianBallOf (g i) (o i) R →
      laplacian (LeviCivita (g i)) (g i) (h i) x = c)
    {ε : ι → ℝ} (hε : ∀ i x, x ∈ riemannianBallOf (g i) (o i) R → |h i x - f i x| ≤ ε i)
    {l : Filter ι} (hεlim : Tendsto ε l (𝓝 0)) {D : ℝ} :
    let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
    let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
    (∀ i, (∫ x, |laplacian (LeviCivita (g i)) (g i) (f i) x|
      ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) ≤ D) →
    Tendsto (fun i => ∫ x, normGradSqFun (g i) (fun y => h i y - f i y) x
        ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) (R / 2)])
      l (𝓝 0) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
  let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hD
  have hdata (i : ι) := poisson_difference_laplacian_integrable_and_average_le
    (g i) (hg i) (o i) hR (hf i) (hh i) c (hΔ i)
  apply tendsto_normGradSq_halfBall_average_zero_of_contMDiffOn N g hg hn o
    hδ hR hscale hRic (fun i y => h i y - f i y)
    (fun i => (hh i).sub (hf i).contMDiffOn) hε hεlim (D := |c| + D)
    (fun i => (hdata i).1)
  intro i
  exact (hdata i).2.trans (add_le_add le_rfl (hD i))

/-- Actual constant-Poisson corrections preserve the quarter-mean normalization
uniformly on the inner ball when their scalar errors vanish.  The PDE and buffer
derive all difference-gradient integrability and energy convergence. -/
theorem poisson_meanDefect_halfBall_normalization_uniform_error_tendsto_zero
    {ι : Type*} (N : ι → Type*)
    [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
    [∀ i, T2Space (TangentBundle I (N i))] [∀ i, SigmaCompactSpace (N i)]
    [∀ i, ConnectedSpace (N i)]
    (g : ∀ i, SmoothRiemannianMetric I (N i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (hn : 2 ≤ Module.finrank ℝ E)
    (o : ∀ i, N i) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (f h : ∀ i, N i → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf (g i) (o i) R))
    (c : ℝ) (hΔ : ∀ i x, x ∈ riemannianBallOf (g i) (o i) R →
      laplacian (LeviCivita (g i)) (g i) (h i) x = c)
    {ε : ι → ℝ} (hε : ∀ i x, x ∈ riemannianBallOf (g i) (o i) R → |h i x - f i x| ≤ ε i)
    {l : Filter ι} (hεlim : Tendsto ε l (𝓝 0)) {D F : ℝ} :
    let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
    let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
    (∀ i, (∫ x, |laplacian (LeviCivita (g i)) (g i) (f i) x|
      ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) ≤ D) →
    (∀ i, (∫ x, normGradSqFun (g i) (f i) x
      ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) (R / 2)]) ≤ F) →
    ∀ τ : ℝ, 0 < τ → ∀ᶠ i in l, ∀ x ∈ riemannianBallOf (g i) (o i) (R / 2),
      |(h i x + (∫ y, squaredDistanceDefect (g i) (h i) y
          ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) (R / 2)]) / 4) -
        (f i x + (∫ y, squaredDistanceDefect (g i) (f i) y
          ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) (R / 2)]) / 4)|
        < τ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
  let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hD hF
  let μ (i : ι) := riemannianVolumeMeasure I (N i) (g i)
  let Ω (i : ι) := riemannianBallOf (g i) (o i) R
  let B (i : ι) := riemannianBallOf (g i) (o i) (R / 2)
  have hB (i : ι) : IsOpen (B i) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hsub (i : ι) : B i ⊆ Ω i := riemannianBallOf_mono (g i) (o i) (by linarith)
  have hm (i : ι) : μ i (B i) ≠ 0 ∧ μ i (B i) ≠ ⊤ :=
    riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) (by positivity)
  have hfi (i : ι) : IntegrableOn (normGradSqFun (g i) (f i)) (B i) (μ i) :=
    integrableOn_normGradSq_innerBall_of_contMDiffOn (g i) (hg i) (o i) (R := R)
      (by positivity) (by linarith) (hf i).contMDiffOn
  have hwi (i : ι) : IntegrableOn (normGradSqFun (g i) (fun y => h i y - f i y))
      (B i) (μ i) :=
    integrableOn_normGradSq_innerBall_of_contMDiffOn (g i) (hg i) (o i) (R := R)
      (by positivity) (by linarith) ((hh i).sub (hf i).contMDiffOn)
  have hscalar (i : ι) : IntegrableOn (f i) (B i) (μ i) := by
    let : IsLocallyFiniteMeasure (μ i) := riemannianVolumeMeasure_isLocallyFiniteMeasure (g i)
    exact ((hf i).continuous.continuousOn.integrableOn_compact
      ((hg i).closedEBall_isCompact (o i) (R / 2))).mono_set
      (fun _ hx => (show riemannianEDistOf (g i) (o i) _ < ENNReal.ofReal (R / 2) from hx).le)
  have hWlim := tendsto_poisson_difference_halfBall_average_zero N g hg hn o
    hδ hR hscale hRic f h hf hh c hΔ hε hεlim hD
  exact meanSquaredDistanceDefect_normalization_uniform_error_tendsto_zero N g μ B hB
    (fun i => (hm i).1) (fun i => (hm i).2) f h (fun i => (hf i).contMDiffOn)
    (fun i => (hh i).mono (hsub i)) hscalar hfi hwi hF (fun _ => le_rfl)
    (fun i x hx => hε i x (hsub i hx)) hWlim hεlim

end RicciFlow.Analysis.Elliptic
