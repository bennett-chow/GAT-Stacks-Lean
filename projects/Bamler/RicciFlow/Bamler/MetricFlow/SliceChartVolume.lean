/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SliceMetric
import DifferentialGeometry.Analysis.Integration.Measure.PullbackPartial
/-! # Exact ordinary-volume localization in canonical slice charts -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
universe u
namespace Bamler.MetricFlow
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

/-- The canonical slice measure localizes exactly to the original regular-chart metric. -/
theorem RegularChart.volume_inter_range_toSliceManifold
    {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (φ : F.RegularChart) {t : ℝ} {n : ℕ} (ht : t ∈ φ.openTimes) (hn : φ.dim = n)
    {E : Set (SliceManifold F t n)} (hE : MeasurableSet E) :
    let : SigmaCompactSpace (SliceManifold F t n) := SliceManifold.sigmaCompactSpace hI hIn
    riemannianVolumeMeasure (𝓡 n) (SliceManifold F t n) (SliceManifold.metric F t n)
      (E ∩ range (φ.toSliceManifold ht hn)) =
      riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)
        ((φ.toSliceManifold ht hn) ⁻¹' E) := by
  classical
  intro hSigma
  let : BorelSpace φ.Carrier := ⟨rfl⟩
  let : BorelSpace (SliceManifold F t n) := ⟨rfl⟩
  rcases isEmpty_or_nonempty φ.Carrier with h | h
  · have he : range (φ.toSliceManifold ht hn) = ∅ := by
      ext z
      constructor
      · rintro ⟨x, _⟩
        exact h.false x
      · exact False.elim
    have hp : (φ.toSliceManifold ht hn) ⁻¹' E = ∅ := by
      ext x
      exact (h.false x).elim
    rw [he, inter_empty, hp, measure_empty, measure_empty]
  · let : Nonempty φ.Carrier := h
    have hv := setLIntegral_image_partialDiffeomorph
      (φ.sliceManifoldPartialDiffeomorph ht hn) (φ.metric t) (SliceManifold.metric F t n)
      (⊤ : TopologicalSpace.Opens φ.Carrier) (by simp)
      (fun x _ v w => (φ.inner_sliceMetric_toSliceManifold ht hn x v w).symm)
      (hE.preimage (φ.continuous_toSliceManifold ht hn).measurable)
      (subset_univ _) (fun _ => (1 : ℝ≥0∞))
    simpa only [RegularChart.coe_sliceManifoldPartialDiffeomorph,
      image_preimage_eq_inter_range, lintegral_const, one_mul,
      Measure.restrict_apply_univ] using hv

end Bamler.MetricFlow
