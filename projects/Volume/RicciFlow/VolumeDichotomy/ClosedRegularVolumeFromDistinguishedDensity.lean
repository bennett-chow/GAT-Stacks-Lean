/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularChartPositiveDensity
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Ordinary volume on a regular slice from its distinguished density

Bamler II, Theorem 9.12(d), identifies the pullback of the distinguished
probability with a smooth positive density times chart volume at an interior
time. Dividing by that same density gives one ambient measure which pulls
back to the ordinary metric volume in every such chart, including overlaps.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ENNReal Topology
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

private theorem comap_weight_of_embedding {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) (e : X → Y) (he : MeasurableEmbedding e) (w : Y → ℝ≥0∞) :
    (μ.withDensity w).comap e = (μ.comap e).withDensity (w ∘ e) := by
  ext s hs
  rw [he.comap_apply,withDensity_apply _ (he.measurableSet_image.2 hs),withDensity_apply _ hs]
  have hmap : ((μ.comap e).restrict s).map e = μ.restrict (e '' s) := by
    rw [he.restrict_comap, he.map_comap, Measure.restrict_restrict he.measurableSet_range,
      inter_eq_right.mpr (image_subset_range e s)]
  rw [← hmap]
  exact he.lintegral_map w

variable {J : Set ℝ} (Q : MetricFlowPair.{u} J) (hI : Q.times.OrdConnected)

/-- Unweight the actual distinguished probability at time `t`. Taking the
real reciprocal first makes the weight zero wherever the density is zero. -/
def closedRegularSliceVolume (t : Q.times) : Measure (Q.flow.Slice t) :=
  (Q.conjugate.probability t : Measure (Q.flow.Slice t)).withDensity
    fun x => ENNReal.ofReal ((nonterminalDensity hI Q.conjugate ⟨t,x⟩)⁻¹)

/-- Every regular chart at the specified interior time sees precisely its
Riemannian volume. The time and distinguished probability agree for all
of these charts. -/
theorem closedRegularSliceVolume_comap (φ : Q.flow.RegularChart) {t : ℝ}
    (ht : t ∈ φ.openTimes) (hearlier : ∃ a ∈ Q.times, a < t)
    (hlater : ∃ b ∈ Q.times, t < b) :
    (closedRegularSliceVolume Q hI ⟨t,φ.times_subset ht.1⟩).comap (φ.slice ⟨t,ht.1⟩) =
      riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) := by
  let : BorelSpace φ.Carrier := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf _
  let k (x : φ.Carrier) := nonterminalDensity hI Q.conjugate (φ.toSpaceTime (x,⟨t,ht.1⟩))
  have hn : ¬ IsGreatest Q.times t := by
    obtain ⟨b,hb,gt⟩ := hlater
    exact fun hm => (not_le.mpr gt) (hm.2 hb)
  have hk : Continuous k := continuous_nonterminalDensity hI Q.conjugate φ ht hn
  have hp (x : φ.Carrier) : 0 < k x :=
    nonterminalDensity_pos_of_mem_regularPart Q hI
      (φ.isRegularPoint (x,⟨t,ht.1⟩) ht.2) hearlier hlater
  rw [closedRegularSliceVolume, comap_weight_of_embedding _ _
    (φ.measurableEmbedding_slice_of_sigmaCompact ht.1),
    comap_eq_withDensity_nonterminalDensity hI Q.conjugate φ ht hn]
  let ν := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)
  change (ν.withDensity (fun x => ENNReal.ofReal (k x))).withDensity
    (fun x => ENNReal.ofReal ((k x)⁻¹)) = ν
  have w (x : φ.Carrier) : ENNReal.ofReal ((k x)⁻¹) = (ENNReal.ofReal (k x))⁻¹ :=
    ENNReal.ofReal_inv_of_pos (hp x)
  simp_rw [w]
  exact withDensity_inv_same hk.measurable.ennreal_ofReal
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)

/-- The image formula holds for all Borel pieces, with no condition on
the boundary of the piece. -/
theorem closedRegularSliceVolume_image (φ : Q.flow.RegularChart) {t : ℝ}
    (ht : t ∈ φ.openTimes) (hearlier : ∃ a ∈ Q.times, a < t) (hlater : ∃ b ∈ Q.times, t < b)
    (S : Set φ.Carrier) :
    closedRegularSliceVolume Q hI ⟨t,φ.times_subset ht.1⟩ (φ.slice ⟨t,ht.1⟩ '' S) =
      riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) S := by
  rw [← (φ.measurableEmbedding_slice_of_sigmaCompact ht.1).comap_apply,
    closedRegularSliceVolume_comap Q hI φ ht hearlier hlater]

end RicciFlow.VolumeDichotomy
