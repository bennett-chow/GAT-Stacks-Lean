/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts
import RicciFlow.Analysis.Integration.Measure.MetricScaling

/-! # Exact integral evolution under parabolic scaling -/

set_option autoImplicit false
noncomputable section
open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

open Pseudolocality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual integral evolution of the rescaled density is exactly the
original evolution at corresponding times. This includes the equal-time
initial value, and needs no equation, time ordering, sign, continuity or
integrability assumptions on the density and initial function. -/
theorem kernelEvolution_rescaled (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) {c : ℝ} (hc : 0 < c) (t₀ s t : ℝ) (φ : M → ℝ) (x : M) :
    kernelEvolution (rescaledMetricFamily g c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (s - t₀)) φ (c * (t - t₀)) x = kernelEvolution g K s φ t x := by
  by_cases hts : t = s
  · subst t
    rw [kernelEvolution_self, kernelEvolution_self]
  have hts' : c * (t - t₀) ≠ c * (s - t₀) := by
    intro hh
    have hdifference := mul_left_cancel₀ hc.ne' hh
    exact hts (by linarith only [hdifference])
  have htime (r : ℝ) : t₀ + c * (r - t₀) / c = r := by
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  simp only [kernelEvolution, ite_eq_right hts', ite_eq_right hts, rescaledKernel,
    sliceVolume, rescaledMetricFamily, htime, mul_assoc]
  exact integral_scaleMetric_density (g s) hc (fun y => K x t y s * φ y)

end RicciFlow.Analysis.Heat.Evolving
