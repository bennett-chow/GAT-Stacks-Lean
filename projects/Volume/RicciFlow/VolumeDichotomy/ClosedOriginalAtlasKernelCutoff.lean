/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceCutoff
import RicciFlow.VolumeDichotomy.ClosedOriginalChartRadiusZeroMass
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSignedLimit
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceRange
import RicciFlow.VolumeDichotomy.ClosedKernelSpatialRadiusCutoff

/-! # Spatial cutoff removal on the original transition measures -/

noncomputable section
open Set Filter TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- At each earlier time, the same smooth radius cutoffs work simultaneously for
every later pole whose transition gives full mass to the prescribed atlas,
including the terminal pole. Each integral uses the pullback of that very kernel. -/
theorem original_kernel_integral_of_spatial_atlas_cutoffs
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (s : Iio h)
    (r : ℕ → ℝ) (pos : ∀ k, 0 < r k) (shrink : Tendsto r atTop (𝓝 0)) :
    let τ : Q.times := ⟨s, full.ge (mem_Iic.mpr s.2.le)⟩
    let τo : (P.originalOpenPairs none).times := ⟨s, s.2, τ.2⟩
    let V := P.originalAtlasSliceDomain σ K s 4
    let e (z : V) : Q.flow.Slice τ := SliceManifold.toSlice τo.2 z.val
    let g := (SliceManifold.metric (P.originalOpenPairs none).flow s 4).restrictOpen V
    let U : Set (Q.flow.Slice τ) := ⋃ j : {i // (s : ℝ) ∈ interior (K i).lim.times},
      range ((K j.val).lim.slice ⟨s, interior_subset j.property⟩)
    ∃ χ : ℕ → V → ℝ, (∀ k, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (χ k)) ∧
      (∀ k z, χ k z ∈ Icc 0 1) ∧ (∀ k z, Real.sqrt (normGradSqFun g (χ k) z) ≤
        (12 * Classical.choose Real.exists_pos_deriv_smoothCutoff_bound) / r k) ∧
      (∀ (j : ι) (p : (K j).lim.Carrier) (ht : (s : ℝ) ∈ (K j).lim.times)
        (z : V), (K j).lim.toSpaceTime (p, ⟨s, ht⟩) =
          (z.val : (P.originalOpenPairs none).flow.regularPart).val →
        ∀ k, (P.originalAncientChartRadius σ (K j) s p ≤ ENNReal.ofReal (r k) → χ k z = 0) ∧
          (ENNReal.ofReal (2 * r k) ≤ P.originalAncientChartRadius σ (K j) s p → χ k z = 1)) ∧
      ∀ (t : Q.times) (hst : τ < t) (x : Q.flow.Slice t),
        let μ := Q.flow.kernel τ t hst.le x
        μ U = 1 → ∀ w : Q.flow.Slice τ → ℝ, Integrable w μ →
          Tendsto (fun k => ∫ z, χ k z * w (e z) ∂μ.comap e) atTop (𝓝 (∫ y, w y ∂μ)) := by
  classical
  intro τ τo V e g U
  let F := (P.originalOpenPairs none).flow
  let conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ hH
  have ord := (P.original_strict_past_setting full conc).ordConnected_times none
  have many := P.originalOpenPairs_nontrivial full none
  let : SigmaCompactSpace (SliceManifold F s 4) := SliceManifold.sigmaCompactSpace ord many
  let : BorelSpace (SliceManifold F s 4) := borelSpace_borelOf _
  have he : MeasurableEmbedding e :=
    (SliceManifold.measurableEmbedding_toSlice (F := F) (n := 4) ord many τo.2).comp
      V.isOpenEmbedding'.measurableEmbedding
  obtain ⟨R, chart, cutoff⟩ :=
    P.exists_original_smooth_cutoffs_on_ancient_atlas_slices full conc σ hσ K
  choose χ sm unit low high grad using fun k => cutoff s 4 (r k) (pos k)
  refine ⟨χ, sm, unit, grad, ?_, ?_⟩
  · intro j p ht z eq k
    have value := chart j p ⟨s, ht⟩
    rw [eq] at value
    exact ⟨fun h => low k z (value.trans_le h), fun h => high k z (h.trans_eq value.symm)⟩
  · intro t hst x μ cover w hw
    have image : range e = U := P.original_atlas_slice_range σ K τo hdim
    let : IsProbabilityMeasure μ := (Q.flow.kernelProbability τ t hst.le x).property
    have all : range e ∈ ae μ := (mem_ae_iff_prob_eq_one he.measurableSet_range).mpr
      (image ▸ cover)
    have unrestricted : μ.restrict (range e) = μ := Measure.restrict_eq_self_of_ae_mem all
    -- Each point has its chart radius computed on the same rows as the zero-mass theorem.
    have positive := (P.original_chart_radius_positive_ae_on_selected_slices
      hdim full hpole hH h17 hthree σ hσ s).2 t hst x
    suffices lim : Tendsto (fun k => ∫ z, χ k z * w (e z) ∂μ.comap e) atTop
        (𝓝 (∫ y in range e, w y ∂μ)) by simpa only [unrestricted] using lim
    apply closedKernel_integral_of_spatial_radius_cutoffs he μ
      (fun z : V => R (z.val : F.regularPart)) _ χ (fun k => (sm k).continuous.measurable)
      unit r shrink high w hw
    filter_upwards [positive] with y hy z hz
    obtain ⟨j, rest⟩ := mem_iUnion.mp z.property
    obtain ⟨ht, rest⟩ := mem_iUnion.mp rest
    obtain ⟨hn, p, eq⟩ := mem_iUnion.mp rest
    have hit := congrArg (fun z : SliceManifold F s 4 => (z : F.regularPart).val) eq
    have val := congrArg (SliceManifold.toSlice (F := F) τo.2) eq
    exact (hy (K j) p (interior_subset ht) (val.trans hz)).trans_eq
      ((chart j p ⟨s, interior_subset ht⟩).symm.trans (congrArg R hit))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
