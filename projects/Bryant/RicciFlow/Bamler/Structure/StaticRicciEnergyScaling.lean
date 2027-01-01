/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostStatic
import RicciFlow.Bamler.Structure.SplittingBandScaling
import RicciFlow.Analysis.Heat.Evolving.KernelSpacetimeScaling
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling

/-! # Exact invariance of the normalized almost-static Ricci energy -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual normalized Ricci energy is invariant, including infinite
integrals and empty bands. This does not assert invariance of the separate
unnormalized scalar-mean field in the printed almost-static definition. -/
theorem staticRicciEnergy_rescaled
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {c : ℝ} (hc : 0 < c) (t₀ T ε r : ℝ) (p : M) :
    staticRicciEnergy (rescaledMetricFamily g c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (T - t₀)) ε (Real.sqrt c * r) p = staticRicciEnergy g K T ε r p := by
  let A := Icc (splittingStart T ε r) (splittingEnd T ε r)
  let B := Icc (splittingStart (c * (T - t₀)) ε (Real.sqrt c * r))
    (splittingEnd (c * (T - t₀)) ε (Real.sqrt c * r))
  let G := rescaledMetricFamily g c hc t₀
  let K' := rescaledKernel (Module.finrank ℝ E) K c t₀
  let f (t : ℝ) (x : M) := ENNReal.ofReal (normSq0S (g t) x 2 (metricRicciAt (g t) x))
  let V := ∫⁻ t in B, ∫⁻ x, f (t₀ + t / c) x
    ∂conjugateKernelMeasure G K' (c * (T - t₀)) p t
  have hband : (fun t : ℝ => t₀ + t / c) ⁻¹' A = B :=
    preimage_splitting_band_rescaled hc t₀ T ε r
  have htrans : ENNReal.ofReal c⁻¹ * V =
      ∫⁻ t in A, ∫⁻ x, f t x ∂conjugateKernelMeasure g K T p t := by
    have hh := conjugate_spacetime_lintegral_rescaled g K hc t₀ T p A f
    rw [hband] at hh
    simpa only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] using hh
  have hpoint (t : ℝ) (x : M) :
      ENNReal.ofReal (normSq0S (G t) x 2 (metricRicciAt (G t) x)) =
        ENNReal.ofReal (c⁻¹ ^ 2) * f (t₀ + t / c) x := by
    dsimp only [G, rescaledMetricFamily, f]
    rw [metricRicciAt_scaleMetric, normSq0S_scale, ENNReal.ofReal_mul (sq_nonneg _)]
  have hfactor : (Real.sqrt c * r) ^ 2 * c⁻¹ ^ 2 = r ^ 2 * c⁻¹ := by
    rw [mul_pow, Real.sq_sqrt hc.le]
    field_simp [hc.ne']
  have hfactorE : ENNReal.ofReal ((Real.sqrt c * r) ^ 2) *
      ENNReal.ofReal (c⁻¹ ^ 2) = ENNReal.ofReal (r ^ 2) * ENNReal.ofReal c⁻¹ := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), hfactor, ENNReal.ofReal_mul (sq_nonneg _)]
  change ENNReal.ofReal ((Real.sqrt c * r) ^ 2) *
      (∫⁻ t in B, ∫⁻ x, ENNReal.ofReal (normSq0S (G t) x 2 (metricRicciAt (G t) x))
        ∂conjugateKernelMeasure G K' (c * (T - t₀)) p t) =
      ENNReal.ofReal (r ^ 2) * (∫⁻ t in A, ∫⁻ x, f t x ∂conjugateKernelMeasure g K T p t)
  simp_rw [hpoint, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change ENNReal.ofReal ((Real.sqrt c * r) ^ 2) *
      (ENNReal.ofReal (c⁻¹ ^ 2) * V) = _
  rw [← mul_assoc, hfactorE, mul_assoc, htrans]

end RicciFlow.Bamler.Structure
