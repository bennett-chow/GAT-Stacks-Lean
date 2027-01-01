/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityKernelGapDensity
import RicciFlow.VolumeDichotomy.RegularSliceCompactMass
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel

/-! # Time continuity of actual transition mass on a transported compact chart set

The pole and kernel stay fixed while the same compact in the regular chart
moves between slices. Bamler III v2, Theorem 15.28(d), initial energy collar.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Integral.Measure RicciFlow.Geometry
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry.Metric.Family
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] borelOf

/-- Integration on a compact set preserves joint continuity in the parameter
under a locally finite reference measure. The compact may have positive boundary mass. -/
private theorem continuous_integral_on_compact {A X : Type*} [TopologicalSpace A]
    [CompactSpace A] [FirstCountableTopology A] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K)
    (v : A → X → ℝ) (hv : Continuous (Function.uncurry v)) :
    Continuous (fun t => ∫ x in K, v t x ∂μ) := by
  obtain ⟨B, hB⟩ := (isCompact_univ.prod hK).exists_bound_of_continuousOn hv.continuousOn
  let : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  apply continuousAt_of_dominated (bound := fun _ => B)
  · exact Eventually.of_forall fun t =>
      (hv.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun t => (ae_restrict_mem hK.measurableSet).mono fun x hx =>
      hB (t, x) ⟨mem_univ _, hx⟩
  · exact integrable_const _
  · exact ae_of_all _ fun x => (hv.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- On the common smooth time band, the actual backward transition gives
continuous mass to the moving images of any compact set in the chart. -/
theorem regularChart_continuous_kernel_real_image {h : ℝ} (F : MetricFlow.{u} (Iio h))
    (φ : F.RegularChart) (p : F.SpaceTime) {c d : ℝ} (hcd : c ≤ d)
    (hc : c ∈ φ.kernelTimes p.time) (hd : d ∈ φ.kernelTimes p.time)
    {K : Set φ.Carrier} (hK : IsCompact K) :
    let ht (t : Icc c d) := (φ.ordConnected_kernelTimes p.time).out hc hd t.2
    Continuous (fun t : Icc c d =>
      (F.kernel ⟨t, φ.times_subset (ht t).1⟩ p.time (ht t).2.1.le p.point).real
        (φ.slice ⟨t, (ht t).1⟩ '' K)) := by
  intro ht
  let : BorelSpace φ.Carrier := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric c)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  let D (t : Icc c d) (x : φ.Carrier) :=
    riemannianVolumeDensity (φ.metric c) (φ.metric t) x * φ.kernelDensity p t x
  have hflow := φ.isRicciFlowOn.locallySmooth c hc.1 d hd.1 hcd
  have hρ := riemannianVolumeDensity_family_continuousOn (φ.metric c) φ.metric fun α i j =>
    (chartGramMatrix_joint_contMDiffOn φ.metric (Icc c d) hflow.contMDiffOn α i j).continuousOn
  have hv := (φ.isConjugateHeatOn_kernelDensity p hc hd hcd).jointCont
  let T (z : Icc c d × φ.Carrier) := ((z.1 : ℝ), z.2)
  have hT : Continuous T := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hD : Continuous (Function.uncurry D) := continuousOn_univ.mp
    ((hρ.comp hT.continuousOn (fun z _ => ⟨z.1.2, mem_univ _⟩)).mul
      (hv.comp hT.continuousOn fun z _ => ⟨z.1.2, mem_univ _⟩))
  apply (continuous_integral_on_compact μ hK D hD).congr
  intro t
  let st : Iio h := ⟨t, φ.times_subset (ht t).1⟩
  have acc := isLeftAccumulationTime_of_ordConnected ordConnected_Iio st (exists_lt st)
  have hm := φ.measurableEmbedding_slice (ht t).1 acc
  have he := hm.comap_apply (F.kernel st p.time (ht t).2.1.le p.point) K
  have hk := φ.comap_kernel_eq_withDensity_kernelDensity p (ht t)
  have hρm := (riemannianVolumeDensity_contMDiff (φ.metric c) (φ.metric t)).continuous.measurable
  have hvm := (φ.continuous_kernelDensity p (ht t)).measurable
  have hnon (x : φ.Carrier) : 0 ≤ D t x :=
    mul_nonneg (riemannianVolumeDensity_pos _ _ x).le (φ.kernelDensity_nonneg p (ht t) x)
  have hi := ((hD.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
    (μ := μ) hK : IntegrableOn (D t) K μ)
  unfold Measure.real
  rw [← he, hk, riemannianVolumeMeasure_eq_withDensity (φ.metric c) (φ.metric t),
    ← withDensity_mul _ hρm.ennreal_ofReal hvm.ennreal_ofReal,
    withDensity_apply _ hK.measurableSet]
  have hw (x : φ.Carrier) : ENNReal.ofReal (D t x) = ENNReal.ofReal
      (riemannianVolumeDensity (φ.metric c) (φ.metric t) x) *
        ENNReal.ofReal (φ.kernelDensity p t x) :=
    ENNReal.ofReal_mul (riemannianVolumeDensity_pos _ _ _).le
  simp_rw [Pi.mul_apply, ← hw]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnon),
    ENNReal.toReal_ofReal (integral_nonneg hnon)]

end RicciFlow.VolumeDichotomy
