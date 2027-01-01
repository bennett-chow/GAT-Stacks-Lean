/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Rigidity.GapUnscaling
import RicciFlow.Analysis.Entropy.SlicePerelmanScaling
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityConsumerLemmas
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts

/-! # Unscale the same negative density integral and backward-time ball -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Geometry.Integration
open scoped Manifold ContDiff
namespace RicciFlow.Pseudolocality.Rigidity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open RicciFlow.Analysis.Entropy RicciFlow.Analysis.Heat.Evolving

/-- Exact original-ball integral invariance for the actual Harnack density
of an explicitly rescaled positive smooth scalar density. -/
theorem rescaled_harnack_ball_integral_eq_original
    (g : ℝ → SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    {c tau : ℝ} (hc : 0 < c) (htau : 0 < tau) (T : ℝ) (p : M) :
    (∫ x in riemannianBallOf (rescaledMetricFamily g c hc T (-tau)) p (Real.sqrt tau),
      slicePerelmanV (rescaledMetricFamily g c hc T (-tau))
        (fun y => c ^ (-(Module.finrank ℝ E : ℝ) / 2) * u y) tau x
        ∂riemannianVolumeMeasure I M (rescaledMetricFamily g c hc T (-tau))) =
      ∫ x in riemannianBallOf (g (T - tau / c)) p (Real.sqrt (tau / c)),
        slicePerelmanV (g (T - tau / c)) u (tau / c) x
          ∂riemannianVolumeMeasure I M (g (T - tau / c)) := by
  apply rescaled_ball_integral_eq_original g hc T tau p
  intro x
  have hh := slicePerelmanV_scaled_density (g (T - tau / c)) hu hpos hc
    (div_pos htau hc) x
  simpa only [rescaledMetricFamily, show T + -tau / c = T - tau / c by ring,
    mul_div_cancel₀ _ hc.ne'] using hh

/-- The same equality for the explicitly rescaled original kernel expression.
This does not assert existence or uniqueness of a rescaled fundamental solution. -/
theorem rescaled_kernel_harnack_ball_integral_eq_original
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {c tau : ℝ} (hc : 0 < c) (htau : 0 < tau) (T : ℝ) (p : M)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalDensity K p T (tau / c)))
    (hpos : ∀ x, 0 < terminalDensity K p T (tau / c) x) :
    (∫ x in riemannianBallOf (rescaledMetricFamily g c hc T (-tau)) p (Real.sqrt tau),
      slicePerelmanV (rescaledMetricFamily g c hc T (-tau))
        (terminalDensity (rescaledKernel (Module.finrank ℝ E) K c T) p 0 tau) tau x
        ∂riemannianVolumeMeasure I M (rescaledMetricFamily g c hc T (-tau))) =
      ∫ x in riemannianBallOf (g (T - tau / c)) p (Real.sqrt (tau / c)),
        slicePerelmanV (g (T - tau / c)) (terminalDensity K p T (tau / c)) (tau / c) x
          ∂riemannianVolumeMeasure I M (g (T - tau / c)) := by
  have heq : terminalDensity (rescaledKernel (Module.finrank ℝ E) K c T) p 0 tau =
      fun y => c ^ (-(Module.finrank ℝ E : ℝ) / 2) * terminalDensity K p T (tau / c) y := by
    funext y
    have hh := terminalDensity_rescaledKernel (Module.finrank ℝ E) K hc T T (tau / c) p y
    simpa only [sub_self, mul_zero, mul_div_cancel₀ _ hc.ne'] using hh
  rw [heq]
  exact rescaled_harnack_ball_integral_eq_original g hu hpos hc htau T p

end RicciFlow.Pseudolocality.Rigidity
