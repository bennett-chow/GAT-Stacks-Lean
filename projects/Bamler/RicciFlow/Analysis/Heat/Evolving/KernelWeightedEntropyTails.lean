/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelEntropyIntegrability
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-!
# Absolute tails of the actual signed weighted entropy

The original ordered entropy tail law gives uniformly small absolute tails
for every larger closed-ball cutoff, retaining the original eventually bounded
measurable signed weights. No null-boundary assertion is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Ordered tails for signed bounded measurable moving weights and all larger
closed-ball cutoffs follow from the exact original entropy-control contract. -/
theorem weighted_terminal_entropy_closedBall_tails
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (he : ClosedEntropyControl g K a b)
    {T : ℝ} (hT : T ∈ Ioc a b) (p : M) (w : ℝ → M → ℝ)
    (hw : ∀ τ ∈ Ioc (0 : ℝ) (T - a), Measurable (w τ))
    (hb : ∃ C ≥ 0, ∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0, ∀ y, |w τ y| ≤ C) :
    ∀ ε > (0 : ℝ), ∃ A₀ > (0 : ℝ), ∀ A, A₀ ≤ A →
      ∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0,
        (∫ y in (riemannianClosedBallOf (g T) p (A * Real.sqrt τ))ᶜ,
          |terminalPotential (Module.finrank ℝ E) K p T τ y *
            terminalDensity K p T τ y * w τ y| ∂sliceVolume g (T - τ)) ≤ ε := by
  obtain ⟨C, hC, hbound⟩ := hb
  intro ε hε
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨A₀, hA₀, δ, hδ, ht⟩ := (he T hT p).2 (ε / (C + 1)) (div_pos hε hC1)
  refine ⟨A₀, hA₀, fun A hAA => ?_⟩
  have hδev : ∀ᶠ τ : ℝ in 𝓝[Ioc (0 : ℝ) (T - a)] 0, τ < δ :=
    (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds
  have hwi := hK.eventually_integrable_terminal_entropy_mul hT p w hw ⟨C, hC, hbound⟩
  filter_upwards [self_mem_nhdsWithin, hδev, hbound, hwi] with τ hτ hτδ hbw hiw
  let μ := sliceVolume g (T - τ)
  let F (y : M) := terminalPotential (Module.finrank ℝ E) K p T τ y *
    terminalDensity K p T τ y
  let S := (riemannianClosedBallOf (g T) p (A * Real.sqrt τ))ᶜ
  let U := (riemannianBallOf (g T) p (A₀ * Real.sqrt τ))ᶜ
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g (T - τ))
  have hc := hK.classicalCore.continuous_terminal_entropy_density hT hτ p
  have hi : Integrable (fun y => |F y|) μ :=
    integrableOn_univ.mp (hc.abs.continuousOn.integrableOn_compact isCompact_univ)
  have hSU : S ⊆ U := by
    intro y hy hball
    apply hy
    change riemannianEDistOf (g T) p y ≤ ENNReal.ofReal (A * Real.sqrt τ)
    exact hball.le.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAA
      (Real.sqrt_nonneg _)))
  have hsmall : (∫ y in U, |F y| ∂μ) ≤ ε / (C + 1) :=
    ht τ ⟨hτ.1, le_min hτδ.le hτ.2⟩
  calc
    (∫ y in S, |F y * w τ y| ∂μ) ≤ ∫ y in S, C * |F y| ∂μ := by
      apply setIntegral_mono hiw.abs.integrableOn (hi.const_mul C).integrableOn
      intro y
      change |F y * w τ y| ≤ C * |F y|
      rw [abs_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hbw y) (abs_nonneg _)
    _ = C * ∫ y in S, |F y| ∂μ := integral_const_mul _ _
    _ ≤ C * ∫ y in U, |F y| ∂μ := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hi.integrableOn (Eventually.of_forall (fun y => abs_nonneg (F y)))
        (Eventually.of_forall hSU)) hC
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hsmall hC
    _ ≤ ε := by
      have h := mul_le_mul_of_nonneg_right (show C ≤ C + 1 by linarith)
        (div_nonneg hε.le hC1.le)
      have heq : (C + 1) * (ε / (C + 1)) = ε := mul_div_cancel₀ ε hC1.ne'
      exact h.trans heq.le

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
