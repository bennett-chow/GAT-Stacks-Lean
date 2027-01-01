/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompleteEntropyIntegrability
import RicciFlow.Analysis.Heat.Evolving.TerminalVolumeWeight
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityIntegrability

/-! # Complete weighted terminal entropy in the actual evolving volume -/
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

/-- Actual evolving-volume integrability at every positive backward time.
The measurable signed weight may have a separate finite bound at each time;
no joint limit, PDE, lower Gaussian estimate, or finite-volume premise is used. -/
theorem complete_moving_weighted_entropy_integrable
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (p : M)
    {a T k C c Λ : ℝ}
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
    (w : ℝ → M → ℝ)
    (hw : ∀ τ ∈ Ioc (0 : ℝ) (T - a), Measurable (w τ))
    (hb : ∀ τ ∈ Ioc (0 : ℝ) (T - a), ∃ B ≥ 0, ∀ y, |w τ y| ≤ B) :
    ∀ τ ∈ Ioc (0 : ℝ) (T - a),
      Integrable (fun y => terminalPotential (Module.finrank ℝ E) K p T τ y *
        terminalDensity K p T τ y * w τ y) (riemannianVolumeMeasure I M (g (T - τ))) := by
  obtain ⟨hfc, hi, _⟩ := complete_entropy_integrable_and_tails (g T) hc K p
    hk hC hcpos hRic hu hpos hbound
  intro τ hτ
  obtain ⟨B, hB, hbw⟩ := hb τ hτ
  have htime : T - τ ∈ Icc a T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  let f : M → ℝ := fun y => terminalPotential (Module.finrank ℝ E) K p T τ y *
    terminalDensity K p T τ y
  let ρ : M → ℝ := riemannianVolumeDensity (g T) (g (T - τ))
  let D : ℝ := Real.sqrt (Λ ^ Module.finrank ℝ E)
  have hρc : Continuous ρ :=
    (riemannianVolumeDensity_contMDiff (g T) (g (T - τ))).continuous
  have hρ (y : M) : |ρ y| ≤ D := by
    rw [abs_of_pos (riemannianVolumeDensity_pos _ _ y)]
    exact riemannianVolumeDensity_le_of_inner_le (g T) (g (T - τ)) hΛ y
      (hupper (T - τ) htime y)
  have hW (y : M) : |ρ y * w τ y| ≤ D * B := by
    rw [abs_mul]
    exact mul_le_mul (hρ y) (hbw y) (abs_nonneg _) (Real.sqrt_nonneg _)
  have hfi : Integrable (fun y => f y * (ρ y * w τ y))
      (riemannianVolumeMeasure I M (g T)) := by
    apply ((hi τ hτ).abs.mul_const (D * B)).mono'
      ((hfc τ hτ).measurable.mul (hρc.measurable.mul (hw τ hτ))).aestronglyMeasurable
    filter_upwards with y
    change ‖f y * (ρ y * w τ y)‖ ≤ |f y| * (D * B)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hW y) (abs_nonneg _)
  rw [integrable_riemannianVolumeMeasure_iff (g T) (g (T - τ))]
  convert hfi using 1
  funext y
  dsimp only [f, ρ, smul_eq_mul]
  ring

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
