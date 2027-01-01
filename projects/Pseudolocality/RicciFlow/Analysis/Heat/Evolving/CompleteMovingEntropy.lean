/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompleteFixedEntropy
import RicciFlow.Analysis.Heat.Evolving.TerminalVolumeWeight
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityIntegrability

/-! # Complete weighted terminal entropy in the actual evolving volume -/
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open RicciFlow.Analysis.Integration
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The complete signed weighted entropy limit in the actual evolving volume.
The earlier-to-terminal volume density is absorbed into the original measurable
weight; its joint pole limit is one. No global finite-volume premise is used. -/
theorem complete_moving_volume_weighted_entropy_limit
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (p : M)
    {a T k C c Λ : ℝ} (haT : a ≤ T)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a T))
    (hc : RiemannianMetricComplete (g T)) (hΛ : 0 < Λ)
    (hupper : ∀ t ∈ Icc a T, ∀ y, ∀ v : TangentSpace I y,
      (g t).inner y v v ≤ Λ * (g T).inner y v v)
    (hk : 0 ≤ k) (hC : 0 ≤ C) (hcpos : 0 < c)
    (hRic : RicciBoundedBelow (g T) (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * k ^ 2)))
    (hu : ∀ τ ∈ Ioc (0 : ℝ) (T - a), Continuous (terminalDensity K p T τ))
    (hpos : ∀ τ ∈ Ioc (0 : ℝ) (T - a), ∀ y, 0 ≤ terminalDensity K p T τ y)
    (hbound : ∀ τ ∈ Ioc (0 : ℝ) (T - a), ∀ y,
      terminalDensity K p T τ y ≤ C * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf (g T) p y).toReal ^ 2 / (c * τ)))
    (hleading : ∀ R > (0 : ℝ), TendstoUniformlyOn
      (fun τ (v : TangentSpace I p) => normalizedTerminalDensity (Module.finrank ℝ E)
        K p T τ (expMap (g T) p (Real.sqrt τ • v)))
      (fun v => Real.exp (-(g T).inner p v v / 4))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) {v | (g T).inner p v v ≤ R ^ 2})
    (w : ℝ → M → ℝ) (w₀ : ℝ)
    (hw : ∀ τ ∈ Ioc (0 : ℝ) (T - a), Measurable (w τ))
    (hb : ∃ B ≥ 0, ∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0, ∀ y, |w τ y| ≤ B)
    (hl : Tendsto (Function.uncurry w)
      (𝓝[Ioc (0 : ℝ) (T - a) ×ˢ (univ : Set M)] (0, p)) (𝓝 w₀)) :
    (∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0,
      Integrable (fun y => terminalPotential (Module.finrank ℝ E) K p T τ y *
        terminalDensity K p T τ y * w τ y) (riemannianVolumeMeasure I M (g (T - τ)))) ∧
    Tendsto (fun τ => ∫ y, terminalPotential (Module.finrank ℝ E) K p T τ y *
      terminalDensity K p T τ y * w τ y ∂riemannianVolumeMeasure I M (g (T - τ)))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) (𝓝 ((Module.finrank ℝ E : ℝ) / 2 * w₀)) := by
  let W : ℝ → M → ℝ := fun τ y =>
    riemannianVolumeDensity (g T) (g (T - τ)) y * w τ y
  obtain ⟨hWm, hWb, hWl⟩ :=
    terminal_volume_weight_conditions g haT hg hΛ hupper p w w₀ hw hb hl
  obtain ⟨hi, ht⟩ := complete_fixed_volume_weighted_entropy_limit
    (g T) hc K p hk hC hcpos hRic hu hpos hbound hleading W w₀ hWm hWb hWl
  have he (τ : ℝ) :
      (fun y => riemannianVolumeDensity (g T) (g (T - τ)) y •
        (terminalPotential (Module.finrank ℝ E) K p T τ y *
          terminalDensity K p T τ y * w τ y)) =
      (fun y => terminalPotential (Module.finrank ℝ E) K p T τ y *
        terminalDensity K p T τ y * W τ y) := by
    funext y
    dsimp only [W, smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hi] with τ hτ
    rw [integrable_riemannianVolumeMeasure_iff (g T) (g (T - τ)), he]
    exact hτ
  · convert ht using 1
    funext τ
    rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul
      (g T) (g (T - τ)), he]

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
