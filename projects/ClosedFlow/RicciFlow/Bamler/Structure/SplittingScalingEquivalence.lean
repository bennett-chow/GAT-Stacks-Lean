/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingScaling
import RicciFlow.Bamler.Structure.StrongSplittingScaling
import RicciFlow.Analysis.Heat.Evolving.KernelScalingInverse

/-! # Both directions of parabolic splitting invariance -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Weak splitting is equivalent after rescaling; in particular,
nonsplitting transports too, as required by quantitative strata. -/
theorem isWeaklySplit_rescaled_iff
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T : ℝ) {ε r : ℝ} (p : M) (k : ℤ) {c : ℝ} (hc : 0 < c) (t₀ : ℝ)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) :
    IsWeaklySplit (rescaledMetricFamily g c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (T - t₀)) ε (Real.sqrt c * r) p k ↔ IsWeaklySplit g K T ε r p k := by
  have hT : c⁻¹ * (c * (T - t₀) - -c * t₀) = T := by
    field_simp [hc.ne']
    ring
  have hr' : Real.sqrt c⁻¹ * (Real.sqrt c * r) = r := by
    rw [Real.sqrt_inv, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne', one_mul]
  constructor
  · intro h
    have hh := h.rescaled (inv_pos.mpr hc) (-c * t₀) hε
      (mul_pos (Real.sqrt_pos.mpr hc) hr)
    simpa only [rescaledMetricFamily_inverse g hc t₀,
      rescaledKernel_inverse (Module.finrank ℝ E) K hc t₀, hT, hr'] using hh
  · exact fun h => h.rescaled hc t₀ hε hr

/-- Strong splitting is equivalent after rescaling, including its
zero-mean condition and the original signed dimension. -/
theorem isStronglySplit_rescaled_iff
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T : ℝ) {ε r : ℝ} (p : M) (k : ℤ) {c : ℝ} (hc : 0 < c) (t₀ : ℝ)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) :
    IsStronglySplit (rescaledMetricFamily g c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (T - t₀)) ε (Real.sqrt c * r) p k ↔ IsStronglySplit g K T ε r p k := by
  have hT : c⁻¹ * (c * (T - t₀) - -c * t₀) = T := by
    field_simp [hc.ne']
    ring
  have hr' : Real.sqrt c⁻¹ * (Real.sqrt c * r) = r := by
    rw [Real.sqrt_inv, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne', one_mul]
  constructor
  · intro h
    have hh := h.rescaled (inv_pos.mpr hc) (-c * t₀) hε
      (mul_pos (Real.sqrt_pos.mpr hc) hr)
    simpa only [rescaledMetricFamily_inverse g hc t₀,
      rescaledKernel_inverse (Module.finrank ℝ E) K hc t₀, hT, hr'] using hh
  · exact fun h => h.rescaled hc t₀ hε hr

end RicciFlow.Bamler.Structure
