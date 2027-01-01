/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScaleNormalizedStatic
import RicciFlow.Bamler.Structure.StaticRicciEnergyScaling
import RicciFlow.Analysis.Heat.Evolving.NormalizedScalarScaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic

/-! # Both directions of scale-normalized almost-staticity rescaling -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The explicitly scale-normalized predicate is equivalent on the
original and canonical rescaled flow. No kernel equation, Ricci equation,
connectedness or positive dimension is required by these exact identities. -/
theorem isScaleNormalizedAlmostStatic_rescaled_iff
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (T ε r : ℝ) (p : M) {c : ℝ} (hc : 0 < c) (t₀ : ℝ) (ht₀ : t₀ ∈ J.carrier) :
    IsScaleNormalizedAlmostStatic (parabolicSolution S t₀ c hc ht₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (T - t₀)) ε (Real.sqrt c * r) p ↔
      IsScaleNormalizedAlmostStatic S K T ε r p := by
  have htime (t : ℝ) : t₀ + c * (t - t₀) / c = t := by
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  have hback (t : ℝ) : c * (t₀ + t / c - t₀) = t := by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
  have hband {t : ℝ}
      (ht : t ∈ Icc (splittingStart (c * (T - t₀)) ε (Real.sqrt c * r))
        (splittingEnd (c * (T - t₀)) ε (Real.sqrt c * r))) :
      t₀ + t / c ∈ Icc (splittingStart T ε r) (splittingEnd T ε r) :=
    (Set.ext_iff.mp (preimage_splitting_band_rescaled hc t₀ T ε r) t).mpr ht
  have hforward {t : ℝ}
      (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
      c * (t - t₀) ∈ Icc (splittingStart (c * (T - t₀)) ε (Real.sqrt c * r))
        (splittingEnd (c * (T - t₀)) ε (Real.sqrt c * r)) := by
    apply (Set.ext_iff.mp (preimage_splitting_band_rescaled hc t₀ T ε r) _).mp
    simpa only [mem_preimage, htime] using ht
  have hfactor : (Real.sqrt c * r)⁻¹ ^ 2 = c⁻¹ * r⁻¹ ^ 2 := by
    rw [mul_inv_rev, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hc.le]
    ring
  constructor
  · intro h
    refine ⟨h.epsilon_pos, h.epsilon_lt_one,
      (mul_pos_iff_of_pos_left (Real.sqrt_pos.mpr hc)).mp h.radius_pos, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have ht' : c * (t - t₀) ∈
          Icc (splittingStart (c * (T - t₀)) ε (Real.sqrt c * r)) (c * (T - t₀)) := by
        rw [splittingStart_rescaled hc]
        exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right ht.1 t₀) hc.le,
          mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 t₀) hc.le⟩
      have hh := h.time_domain ht'
      change t₀ + c * (t - t₀) / c ∈ J.carrier at hh
      simpa only [htime] using hh
    · have hh := h.ricci_energy
      change staticRicciEnergy (rescaledMetricFamily S.base.metric c hc t₀)
        (rescaledKernel (Module.finrank ℝ E) K c t₀)
        (c * (T - t₀)) ε (Real.sqrt c * r) p ≤ _ at hh
      simpa only [staticRicciEnergy_rescaled] using hh
    · intro t ht
      rw [← normalized_integral_scalar_conjugate_rescaled S.base.metric K hc t₀ T t r p]
      exact h.scalar_upper _ (hforward ht)
    · intro t ht x
      have hh := h.scalar_lower _ (hforward ht) x
      change -ε * (Real.sqrt c * r)⁻¹ ^ 2 ≤
        metricScalarAt (scaleMetric c hc (S.base.metric (t₀ + c * (t - t₀) / c))) x at hh
      rw [htime, metricScalarAt_scaleMetric, hfactor] at hh
      have he : -ε * (c⁻¹ * r⁻¹ ^ 2) = c⁻¹ * (-ε * r⁻¹ ^ 2) := by ring
      rw [he] at hh
      exact (mul_le_mul_iff_right₀ (inv_pos.mpr hc)).mp hh
  · intro h
    refine ⟨h.epsilon_pos, h.epsilon_lt_one,
      mul_pos (Real.sqrt_pos.mpr hc) h.radius_pos, ?_, ?_, ?_, ?_⟩
    · intro t ht
      change t₀ + t / c ∈ J.carrier
      apply h.time_domain
      have hl : c * (splittingStart T ε r - t₀) ≤ t := by
        simpa only [splittingStart_rescaled hc] using ht.1
      have hl' := div_le_div_of_nonneg_right hl hc.le
      have hu' := div_le_div_of_nonneg_right ht.2 hc.le
      rw [mul_div_cancel_left₀ _ hc.ne'] at hl' hu'
      constructor <;> linarith only [hl', hu']
    · change staticRicciEnergy (rescaledMetricFamily S.base.metric c hc t₀)
        (rescaledKernel (Module.finrank ℝ E) K c t₀)
        (c * (T - t₀)) ε (Real.sqrt c * r) p ≤ _
      rw [staticRicciEnergy_rescaled]
      exact h.ricci_energy
    · intro t ht
      have hh := normalized_integral_scalar_conjugate_rescaled
        S.base.metric K hc t₀ T (t₀ + t / c) r p
      rw [hback] at hh
      change (Real.sqrt c * r) ^ 2 *
        (∫ x, metricScalarAt (rescaledMetricFamily S.base.metric c hc t₀ t) x
          ∂conjugateKernelMeasure (rescaledMetricFamily S.base.metric c hc t₀)
            (rescaledKernel (Module.finrank ℝ E) K c t₀) (c * (T - t₀)) p t) ≤ _
      rw [hh]
      exact h.scalar_upper _ (hband ht)
    · intro t ht x
      have hh := mul_le_mul_of_nonneg_left (h.scalar_lower _ (hband ht) x)
        (inv_nonneg.mpr hc.le)
      change -ε * (Real.sqrt c * r)⁻¹ ^ 2 ≤
        metricScalarAt (scaleMetric c hc (S.base.metric (t₀ + t / c))) x
      rw [metricScalarAt_scaleMetric, hfactor]
      calc
        -ε * (c⁻¹ * r⁻¹ ^ 2) = c⁻¹ * (-ε * r⁻¹ ^ 2) := by ring
        _ ≤ _ := hh

/-- Transport the scale-normalized condition to the canonical rescaling. -/
theorem IsScaleNormalizedAlmostStatic.rescaled
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {T ε r : ℝ} {p : M} (h : IsScaleNormalizedAlmostStatic S K T ε r p)
    {c : ℝ} (hc : 0 < c) (t₀ : ℝ) (ht₀ : t₀ ∈ J.carrier) :
    IsScaleNormalizedAlmostStatic (parabolicSolution S t₀ c hc ht₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (T - t₀)) ε (Real.sqrt c * r) p :=
  (isScaleNormalizedAlmostStatic_rescaled_iff S K T ε r p hc t₀ ht₀).mpr h

end RicciFlow.Bamler.Structure
