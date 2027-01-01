/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMeasureScaling
import RicciFlow.MeasureTheory.Integral.AffineTimeChange

/-! # Exact space-time integration under actual kernel rescaling -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Analysis.Heat.Evolving

open Pseudolocality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The space-time Jacobian for the literal rescaled kernel. This is an
identity of nonnegative integrals, including infinity, on any time set.
No heat equation, flow equation or integrability hypothesis is required. -/
theorem conjugate_spacetime_lintegral_rescaled
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {c : ℝ} (hc : 0 < c) (t₀ T : ℝ) (p : M) (A : Set ℝ) (f : ℝ → M → ℝ≥0∞) :
    (∫⁻ t in (fun s : ℝ => t₀ + s / c) ⁻¹' A,
      ∫⁻ x, ENNReal.ofReal c⁻¹ * f (t₀ + t / c) x
        ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t₀)
          (rescaledKernel (Module.finrank ℝ E) K c t₀) (c * (T - t₀)) p t) =
      ∫⁻ t in A, ∫⁻ x, f t x ∂conjugateKernelMeasure g K T p t := by
  have hmeasure (t : ℝ) :
      conjugateKernelMeasure (rescaledMetricFamily g c hc t₀)
        (rescaledKernel (Module.finrank ℝ E) K c t₀) (c * (T - t₀)) p t =
        conjugateKernelMeasure g K T p (t₀ + t / c) := by
    have he : c * (t₀ + t / c - t₀) = t := by
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
    simpa only [he] using conjugateKernelMeasure_rescaled g K hc t₀ T (t₀ + t / c) p
  simp_rw [hmeasure, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simpa only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] using
    lintegral_affine_preimage (fun t => ∫⁻ x, f t x ∂conjugateKernelMeasure g K T p t) A hc t₀

end RicciFlow.Analysis.Heat.Evolving
