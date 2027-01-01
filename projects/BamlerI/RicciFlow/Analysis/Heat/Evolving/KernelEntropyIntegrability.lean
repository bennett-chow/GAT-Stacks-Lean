/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelEntropyEnvelope
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion

/-!
# Integrability of the actual terminal entropy density

The original entropy density is continuous even where the normalized density
vanishes, because real `z * log z` is continuous at zero. Consequently bounded
measurable signed weights are integrable on each actual compact slice. Eventual
boundedness gives exactly eventual integrability in the original consumer law;
no terminal entropy limit or Gaussian bound is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open Pseudolocality

/-- The exact terminal entropy density is continuous on every positive-gap
slice. Strict positivity and any Gaussian estimate are unnecessary. -/
theorem IsClassicalHeatKernelCore.continuous_terminal_entropy_density
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K) {T τ : ℝ}
    (hT : T ∈ Ioc a b) (hτ : τ ∈ Ioc (0 : ℝ) (T - a)) (p : M) :
    Continuous (fun y => terminalPotential (Module.finrank ℝ E) K p T τ y *
      terminalDensity K p T τ y) := by
  have has : a ≤ T - τ := by linarith [hτ.2]
  have hst : T - τ < T := by linarith [hτ.1]
  have hc : Continuous (terminalDensity K p T τ) :=
    (hK.continuousPoles (T - τ) T has hst hT.2).comp
      (continuous_id.prodMk continuous_const)
  have hn : Continuous (normalizedTerminalDensity (Module.finrank ℝ E) K p T τ) :=
    continuous_const.mul hc
  have he (y : M) : terminalPotential (Module.finrank ℝ E) K p T τ y *
      terminalDensity K p T τ y = (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        -(normalizedTerminalDensity (Module.finrank ℝ E) K p T τ y *
          Real.log (normalizedTerminalDensity (Module.finrank ℝ E) K p T τ y)) := by
    rw [terminalPotential_eq_neg_log_normalized _ K p T hτ.1 y,
      terminalDensity_eq_prefactor_mul_normalized (Module.finrank ℝ E) K p T hτ.1 y]
    ring
  exact (continuous_const.mul (Real.continuous_mul_log.comp hn).neg).congr (fun y => (he y).symm)

/-- Any bounded measurable signed spatial weight is integrable against the
actual terminal entropy density on a compact positive-gap slice. -/
theorem IsClassicalHeatKernelCore.integrable_terminal_entropy_mul
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K) {T τ : ℝ}
    (hT : T ∈ Ioc a b) (hτ : τ ∈ Ioc (0 : ℝ) (T - a)) (p : M)
    {w : M → ℝ} (hw : Measurable w) {C : ℝ} (hb : ∀ y, |w y| ≤ C) :
    Integrable (fun y => terminalPotential (Module.finrank ℝ E) K p T τ y *
      terminalDensity K p T τ y * w y) (sliceVolume g (T - τ)) := by
  let μ := sliceVolume g (T - τ)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g (T - τ))
  have hc := hK.continuous_terminal_entropy_density hT hτ p
  have hi : Integrable (fun y => |terminalPotential (Module.finrank ℝ E) K p T τ y *
      terminalDensity K p T τ y|) μ :=
    integrableOn_univ.mp (hc.abs.continuousOn.integrableOn_compact isCompact_univ)
  apply (hi.mul_const C).mono' (hc.measurable.mul hw).aestronglyMeasurable
  filter_upwards with y
  change ‖(terminalPotential (Module.finrank ℝ E) K p T τ y *
    terminalDensity K p T τ y) * w y‖ ≤
    |terminalPotential (Module.finrank ℝ E) K p T τ y * terminalDensity K p T τ y| * C
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _)

/-- The exact integrability component of the original weighted terminal
entropy law holds for every original kernel and all measurable weights which
are uniformly bounded only eventually near the terminal time. -/
theorem IsEvolvingHeatKernel.eventually_integrable_terminal_entropy_mul
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) {T : ℝ} (hT : T ∈ Ioc a b) (p : M)
    (w : ℝ → M → ℝ)
    (hw : ∀ τ ∈ Ioc (0 : ℝ) (T - a), Measurable (w τ))
    (hb : ∃ C ≥ 0, ∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0, ∀ y, |w τ y| ≤ C) :
    ∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0,
      Integrable (fun y => terminalPotential (Module.finrank ℝ E) K p T τ y *
        terminalDensity K p T τ y * w τ y) (sliceVolume g (T - τ)) := by
  obtain ⟨C, _, hC⟩ := hb
  filter_upwards [self_mem_nhdsWithin, hC] with τ hτ hbound
  exact hK.classicalCore.integrable_terminal_entropy_mul hT hτ p (hw τ hτ) hbound

end RicciFlow.Analysis.Heat.Evolving
