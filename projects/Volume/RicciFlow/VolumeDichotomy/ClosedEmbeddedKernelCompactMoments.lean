/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceKernelPotential
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowHeatEvolution
import RicciFlow.VolumeDichotomy.RegularSliceDistinguishedDensity

/-! # Integrability and moments on a physical compact comparison image

A weighted observable may extend continuously through a zero of the density
even when the observable itself is unbounded. The image measure here is the
actual transition measure from the specified later pole.
-/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open TopologicalSpace Bamler Bamler.MetricFlow
open RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
open scoped Manifold Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

/-- A continuous weighted profile on an embedded compact test gives integrability
of the observable itself against the ambient measure and identifies its integral. -/
theorem closedKernel_compact_image_observation {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    [MeasurableSpace Y] (m : Measure X) [IsFiniteMeasureOnCompacts m]
    (μ : Measure Y) (e : X → Y) (he : MeasurableEmbedding e)
    (k : Y → ℝ) (hk : Continuous (k ∘ e)) (hn : ∀ x, 0 ≤ k (e x))
    (density : μ.comap e = m.withDensity (fun x => ENNReal.ofReal (k (e x))))
    (G w : ℝ → ℝ) (hw : Continuous w) (law : ∀ z, 0 ≤ z → w z = z * G z)
    (D : Set X) (hD : IsCompact D) :
    IntegrableOn (G ∘ k) (e '' D) μ ∧
      (∫ y in e '' D, G (k y) ∂μ) = ∫ x in D, w (k (e x)) ∂m := by
  have meas : Measurable (fun x => ENNReal.ofReal (k (e x))) := hk.measurable.ennreal_ofReal
  have replace (x : X) : (ENNReal.ofReal (k (e x))).toReal • G (k (e x)) = w (k (e x)) := by
    rw [ENNReal.toReal_ofReal (hn x), smul_eq_mul, law _ (hn x)]
  have pre := he.integrableOn_iff_comap (f := G ∘ k) (μ := μ) (image_subset_range e D)
  refine ⟨pre.mpr ?_, ?_⟩
  · rw [he.injective.preimage_image D, density, IntegrableOn, restrict_withDensity hD.measurableSet,
      integrable_withDensity_iff_integrable_smul' meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact ((hw.comp hk).continuousOn.integrableOn_compact hD).congr
      (ae_of_all _ fun x => (replace x).symm)
  · have pres : MeasurePreserving e (μ.comap e) (μ.restrict (range e)) :=
      ⟨he.measurable, he.map_comap μ⟩
    have pull := pres.setIntegral_image_emb he (fun y => G (k y)) D
    rw [Measure.restrict_restrict (he.measurableSet_image.mpr hD.measurableSet),
      inter_eq_left.mpr (image_subset_range e D), density,
      setIntegral_withDensity_eq_setIntegral_toReal_smul meas
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hD.measurableSet] at pull
    exact pull.trans (integral_congr_ae (ae_of_all _ replace))

set_option maxHeartbeats 650000 in
-- Comparing the two pullback measures unfolds the dependent slice and the open-subtype volume.
/-- On the original regular chart, pull back the actual transition measure to
the chosen open domain before applying the compact observation formula. -/
theorem closedRegularChart_compact_open_kernel_observation {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart)
    (p : F.SpaceTime) {s : ℝ} (hs : s ∈ φ.openTimes) (hp : s < p.time)
    (U : Opens φ.Carrier) (D : Set U) (hD : IsCompact D)
    (G w : ℝ → ℝ) (hw : Continuous w) (law : ∀ z, 0 ≤ z → w z = z * G z) :
    let τ := (⟨s, φ.times_subset hs.1⟩ : I)
    let e := φ.slice ⟨s, hs.1⟩ ∘ (Subtype.val : U → φ.Carrier)
    let k (y : F.Slice τ) := F.regularPartHeatKernel p ⟨τ, y⟩
    let μ := F.kernel τ p.time hp.le p.point
    IntegrableOn (G ∘ k) (e '' D) μ ∧
      (∫ y in e '' D, G (k y) ∂μ) = ∫ x in D, w (k (e x)) ∂regularChartOpenVolume φ s U := by
  intro τ e k μ
  let : BorelSpace φ.Carrier := ⟨rfl⟩
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 φ.dim) U.isOpen)
  let : IsFiniteMeasureOnCompacts (regularChartOpenVolume φ s U) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts ((φ.metric s).restrictOpen U)
  have emb := φ.measurableEmbedding_slice_of_sigmaCompact hs.1
  have ts := φ.mem_kernelTimes_of_mem_nhdsWithin hI hs.2 (φ.times_subset hs.1) p.time.2 hp
  have eq (z : φ.Carrier) : k (φ.slice ⟨s, hs.1⟩ z) = φ.kernelDensity p s z :=
    regularPartHeatKernel_toSpaceTime_eq hI hIl φ p hs hp z
  have he : MeasurableEmbedding e :=
    emb.comp (U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel U))
  have cont : Continuous (k ∘ e) := ((φ.continuous_kernelDensity p ts).congr
    (fun z => (eq z).symm)).comp continuous_subtype_val
  have nonneg (x : U) : 0 ≤ k (e x) :=
    (φ.kernelDensity_nonneg p ts x.val).trans (eq x.val).ge
  have hd : μ.comap e = (regularChartOpenVolume φ s U).withDensity
      (fun x => ENNReal.ofReal (k (e x))) :=
    comap_chart_density_on_open (φ.metric s) U μ emb
      (fun z => ENNReal.ofReal (k (φ.slice ⟨s, hs.1⟩ z)))
      (comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl φ p hs hp)
  exact closedKernel_compact_image_observation (regularChartOpenVolume φ s U) μ e he k cont
    nonneg hd G w hw law D hD

end RicciFlow.VolumeDichotomy
