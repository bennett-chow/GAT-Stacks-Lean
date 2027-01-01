/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Measure.CompleteFlowVolume
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating the cost of a missed horizontal lift

A trajectory whose weight reaches zero contributes at least its initial
weight to the integrated absolute derivative. In applications the weight is
multiplied by the actual volume Jacobian of the trajectory map. That factor
cancels in the spatial integral by change of variables.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

namespace intervalIntegral

/-- Until a nonnegative weight first vanishes, its initial value is bounded
by the absolute variation budget on the entire observing interval. -/
theorem le_integral_of_hits_zero {w dw cost : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt w (dw t) t)
    (hdi : IntervalIntegrable dw volume 0 T) (hci : IntervalIntegrable cost volume 0 T)
    (hb : ∀ t ∈ Icc 0 T, |dw t| ≤ cost t)
    (hhit : ∃ s ∈ Icc 0 T, w s = 0) :
    w 0 ≤ ∫ t in (0 : ℝ)..T, cost t := by
  obtain ⟨s, hs, hz⟩ := hhit
  have hsub : uIcc 0 s ⊆ uIcc 0 T := by
    rw [uIcc_of_le hs.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right hs.2
  have hi := integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (by simpa only [uIcc_of_le hT] using hsub ht)) (hdi.mono_set hsub)
  rw [hz, zero_sub] at hi
  calc
    w 0 ≤ |∫ t in (0 : ℝ)..s, dw t| := by rw [hi, abs_neg]; exact le_abs_self _
    _ ≤ ∫ t in (0 : ℝ)..s, |dw t| := abs_integral_le_integral_abs hs.1
    _ ≤ ∫ t in (0 : ℝ)..s, cost t := integral_mono_on hs.1 (hdi.abs.mono_set hsub)
      (hci.mono_set hsub) (fun t ht => hb t ⟨ht.1, ht.2.trans hs.2⟩)
    _ ≤ ∫ t in (0 : ℝ)..T, cost t := by
      apply integral_mono_interval le_rfl hs.1 hs.2 _ hci
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (abs_nonneg _).trans (hb t ⟨ht.1.le, ht.2⟩)

end intervalIntegral

namespace DifferentialGeometry.Integral.Measure

open Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Change of variables for a nonnegative cost on a measurable family of
initial points, with the native pullback volume density as Jacobian. -/
theorem setLIntegral_mul_diffeomorph_volumeDensity (g : SmoothRiemannianMetric I M)
    (Φ : M ≃ₘ⟮I, I⟯ M) {S : Set M} (hS : MeasurableSet S) {f : M → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ x in S, ENNReal.ofReal (riemannianVolumeDensity g (Diffeomorph.pullbackMetric g Φ) x) *
      f (Φ x) ∂riemannianVolumeMeasure I M g) =
      ∫⁻ y in Φ '' S, f y ∂riemannianVolumeMeasure I M g := by
  have h := (measurePreserving_riemannianVolume_pullback g Φ).setLIntegral_comp_emb
    Φ.toHomeomorph.measurableEmbedding f S
  rw [riemannianVolumeMeasure_eq_withDensity g (Diffeomorph.pullbackMetric g Φ),
    restrict_withDensity hS] at h
  have hm := (riemannianVolumeDensity_contMDiff g
    (Diffeomorph.pullbackMetric g Φ)).continuous.measurable.ennreal_ofReal
  exact (lintegral_withDensity_eq_lintegral_mul _ (g := fun x => f (Φ x)) hm
    (hf.comp Φ.continuous.measurable)).symm.trans h

end DifferentialGeometry.Integral.Measure
