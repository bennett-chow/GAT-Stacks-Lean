/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.ActualGaussianTails
import RicciFlow.Analysis.Integration.SetVolumeDensity
import RicciFlow.Analysis.Heat.Evolving.TerminalVolumeWeight
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-! # Pure Gaussian tails in the actual moving volumes -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Integration
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A pure upper Gaussian envelope gives integrability and uniform rescaled
tails in every actual moving volume dominated by the same reference metric.
Only the reference metric needs completeness and a Ricci lower bound. -/
theorem moving_gaussian_envelope_integrable_and_tails
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (hc : RiemannianMetricComplete q) (p : M) (f : ℝ → M → ℝ) {T k B c Λ : ℝ}
    (hk : 0 ≤ k) (hB : 0 ≤ B) (hcpos : 0 < c) (hΛ : 0 < Λ)
    (hupper : ∀ τ ∈ Ioc (0 : ℝ) T, ∀ x, ∀ v : TangentSpace I x,
      (g τ).inner x v v ≤ Λ * q.inner x v v)
    (hRic : RicciBoundedBelow q (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * k^2)))
    (hmeas : ∀ τ ∈ Ioc (0 : ℝ) T, Measurable (f τ))
    (hbound : ∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
      |f τ x| ≤ B * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf q p x).toReal^2 / (c * τ))) :
    (∀ τ ∈ Ioc (0 : ℝ) T, Integrable (f τ) (riemannianVolumeMeasure I M (g τ))) ∧
    ∀ ε > (0 : ℝ), ∃ A₀ > (0 : ℝ), ∀ A, A₀ ≤ A → ∀ τ ∈ Ioc (0 : ℝ) T,
      (∫ x in (riemannianClosedBallOf q p (A * Real.sqrt τ))ᶜ, |f τ x|
        ∂riemannianVolumeMeasure I M (g τ)) ≤ ε := by
  let F := fun τ x => riemannianVolumeDensity q (g τ) x * f τ x
  let D := Real.sqrt (Λ ^ Module.finrank ℝ E)
  have hρ (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) T) (x : M) :
      riemannianVolumeDensity q (g τ) x ≤ D :=
    riemannianVolumeDensity_le_of_inner_le q (g τ) hΛ x (hupper τ hτ x)
  have hFmeas (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) T) : Measurable (F τ) :=
    (riemannianVolumeDensity_contMDiff q (g τ)).continuous.measurable.mul (hmeas τ hτ)
  have hFb (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) T) (x : M) :
      |F τ x| ≤ (D * B) * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf q p x).toReal^2 / (c * τ)) := by
    dsimp only [F]
    rw [abs_mul, abs_of_pos (riemannianVolumeDensity_pos q (g τ) x)]
    exact (mul_le_mul (hρ τ hτ x) (hbound τ hτ x) (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      (by ring)
  obtain ⟨hi, ht⟩ := actual_gaussian_envelope_integrable_and_tails q hc p F hk
    (mul_nonneg (Real.sqrt_nonneg _) hB) hcpos hRic
    (fun τ hτ => (hFmeas τ hτ).aestronglyMeasurable) hFb
  refine ⟨?_, ?_⟩
  · intro τ hτ
    rw [integrable_riemannianVolumeMeasure_iff q (g τ)]
    simpa only [smul_eq_mul] using hi τ hτ
  · intro ε hε
    obtain ⟨A₀, hA₀, hb⟩ := ht ε hε
    refine ⟨A₀, hA₀, ?_⟩
    intro A hA τ hτ
    rw [setIntegral_volumeDensity q (g τ) _
      (isClosed_riemannianClosedBallOf q p (A * Real.sqrt τ)).measurableSet.compl]
    have he : (fun x => riemannianVolumeDensity q (g τ) x * |f τ x|) =
        (fun x => |F τ x|) := by
      funext x
      simp only [F, abs_mul, abs_of_pos (riemannianVolumeDensity_pos q (g τ) x)]
    rw [he]
    exact hb A hA τ hτ

end RicciFlow.Analysis.Integration
