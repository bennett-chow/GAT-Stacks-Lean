/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompleteEntropyEnvelope
import RicciFlow.Analysis.Integration.ActualGaussianTails

/-! # Complete entropy integrability and absolute tails from one upper bound -/
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open RicciFlow.Analysis.Integration
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Nonnegative continuous density with a dimensional Gaussian upper bound
has continuous entropy density, absolute integrability, and uniform rescaled
absolute tails in the actual complete reference volume. -/
theorem complete_entropy_integrable_and_tails
    (q : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete q)
    (K : KernelFunction M) (p : M) {a T k C c : ℝ}
    (hk : 0 ≤ k) (hC : 0 ≤ C) (hcpos : 0 < c)
    (hRic : RicciBoundedBelow q (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * k ^ 2)))
    (hu : ∀ τ ∈ Ioc (0 : ℝ) (T - a), Continuous (terminalDensity K p T τ))
    (hpos : ∀ τ ∈ Ioc (0 : ℝ) (T - a), ∀ y, 0 ≤ terminalDensity K p T τ y)
    (hbound : ∀ τ ∈ Ioc (0 : ℝ) (T - a), ∀ y,
      terminalDensity K p T τ y ≤ C * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf q p y).toReal ^ 2 / (c * τ)))
 :
    let f := fun τ y => terminalPotential (Module.finrank ℝ E) K p T τ y *
      terminalDensity K p T τ y
    (∀ τ ∈ Ioc (0 : ℝ) (T - a), Continuous (f τ)) ∧
    (∀ τ ∈ Ioc (0 : ℝ) (T - a), Integrable (f τ) (riemannianVolumeMeasure I M q)) ∧
    ∀ ε > (0 : ℝ), ∃ A₀ > (0 : ℝ), ∀ A, A₀ ≤ A →
      ∀ τ ∈ Ioc (0 : ℝ) (T - a),
        (∫ y in (riemannianClosedBallOf q p (A * Real.sqrt τ))ᶜ, |f τ y|
          ∂riemannianVolumeMeasure I M q) ≤ ε := by
  let f : ℝ → M → ℝ := fun τ y =>
    terminalPotential (Module.finrank ℝ E) K p T τ y * terminalDensity K p T τ y
  have hfc (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) (T - a)) : Continuous (f τ) := by
    have hz : Continuous (normalizedTerminalDensity (Module.finrank ℝ E) K p T τ) :=
      continuous_const.mul (hu τ hτ)
    have he (y : M) : f τ y =
        (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        -(normalizedTerminalDensity (Module.finrank ℝ E) K p T τ y *
          Real.log (normalizedTerminalDensity (Module.finrank ℝ E) K p T τ y)) := by
      dsimp only [f]
      rw [terminalPotential_eq_neg_log_normalized _ K p T hτ.1 y,
        terminalDensity_eq_prefactor_mul_normalized (Module.finrank ℝ E) K p T hτ.1 y]
      ring
    exact (continuous_const.mul (Real.continuous_mul_log.comp hz).neg).congr
      (fun y => (he y).symm)
  obtain ⟨D, hD, henv⟩ := terminal_entropy_gaussian_envelope
    (Module.finrank ℝ E) K p T (fun y => (riemannianEDistOf q p y).toReal)
    hC hcpos hpos hbound
  have hi := actual_gaussian_envelope_integrable_and_tails q hc p f hk hD
    (show 0 < 2 * c by positivity) hRic
    (fun τ hτ => (hfc τ hτ).aestronglyMeasurable) henv
  exact ⟨hfc, hi⟩

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
