/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMeasureScaling
import RicciFlow.Geometry.Metric.WassersteinScaling

/-! # Actual conjugate probabilities and transport under parabolic scaling -/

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

/-- The probability objects agree at corresponding physical times,
including the terminal Dirac case. The two kernel certificates may be
any proofs for the same original and literal rescaled densities. -/
theorem conjugateKernelProbability_rescaled
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b c : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hc : 0 < c) (t₀ : ℝ)
    (hK' : IsEvolvingHeatKernel (rescaledMetricFamily g c hc t₀)
      (c * (a - t₀)) (c * (b - t₀)) (rescaledKernel (Module.finrank ℝ E) K c t₀))
    {s T : ℝ} (has : a ≤ s) (hst : s ≤ T) (hTb : T ≤ b) (p : M) :
    conjugateKernelProbability (rescaledMetricFamily g c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀) hK'
      (mul_le_mul_of_nonneg_left (sub_le_sub_right has t₀) hc.le)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hst t₀) hc.le)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hTb t₀) hc.le) p =
      conjugateKernelProbability g K hK has hst hTb p := by
  apply Subtype.ext
  exact conjugateKernelMeasure_rescaled g K hc t₀ T s p

variable [PreconnectedSpace M]

/-- The actual two-pole transport cost at a common earlier slice
rescales by sqrt(c). Both terminal times and the comparison time may
coincide; no positive time gap or Ricci equation is required. -/
theorem conjugateKernel_wassersteinOne_rescaled
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b c : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hc : 0 < c) (t₀ : ℝ)
    (hK' : IsEvolvingHeatKernel (rescaledMetricFamily g c hc t₀)
      (c * (a - t₀)) (c * (b - t₀)) (rescaledKernel (Module.finrank ℝ E) K c t₀))
    {s T₁ T₂ : ℝ} (has : a ≤ s) (hs₁ : s ≤ T₁) (h₁b : T₁ ≤ b)
    (hs₂ : s ≤ T₂) (h₂b : T₂ ≤ b) (p₁ p₂ : M) :
    riemannianWassersteinOne (rescaledMetricFamily g c hc t₀ (c * (s - t₀)))
      (conjugateKernelProbability (rescaledMetricFamily g c hc t₀)
        (rescaledKernel (Module.finrank ℝ E) K c t₀) hK'
        (mul_le_mul_of_nonneg_left (sub_le_sub_right has t₀) hc.le)
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hs₁ t₀) hc.le)
        (mul_le_mul_of_nonneg_left (sub_le_sub_right h₁b t₀) hc.le) p₁)
      (conjugateKernelProbability (rescaledMetricFamily g c hc t₀)
        (rescaledKernel (Module.finrank ℝ E) K c t₀) hK'
        (mul_le_mul_of_nonneg_left (sub_le_sub_right has t₀) hc.le)
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hs₂ t₀) hc.le)
        (mul_le_mul_of_nonneg_left (sub_le_sub_right h₂b t₀) hc.le) p₂) =
      ENNReal.ofReal (Real.sqrt c) * riemannianWassersteinOne (g s)
        (conjugateKernelProbability g K hK has hs₁ h₁b p₁)
        (conjugateKernelProbability g K hK has hs₂ h₂b p₂) := by
  rw [conjugateKernelProbability_rescaled hK hc t₀ hK' has hs₁ h₁b p₁,
    conjugateKernelProbability_rescaled hK hc t₀ hK' has hs₂ h₂b p₂]
  have ht : t₀ + c * (s - t₀) / c = s := by
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  dsimp only [rescaledMetricFamily]
  rw [ht, riemannianWassersteinOne_scaleMetric]

end RicciFlow.Analysis.Heat.Evolving
