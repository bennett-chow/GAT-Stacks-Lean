/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowOffStratumRadiusProof
import RicciFlow.Bamler.MetricFlow.ModelChangeTransport

/-! # Child (i) of U2: the model change `ℝⁿ ⇝ E` for the splitting regularity assumption

Bamler III, arXiv:2009.03243v2, `Aspt_working_ass` (TeX l.4581–4593).
`SplittingRegularityModelTransportStatement E` (frozen, `NashRowOffStratumRadiusProof.lean:69`)
says that `CanonicalSplittingRegularity (dim E) Δ` (charts in `ℝ^{dim E}`) gives
`NativeSplittingRegularity E Δ` (charts in `E`). An `E`-modelled flow `(M, g, K)` is read in
the model `ℝ^{dim E}` as `ModelChanged E M` (same points, `modelChangedMetric`, same kernel).

* `isRicciFlowOn_modelChanged_of_ordConnected` (**proved**): a Ricci flow on an order-connected
  time set containing a nondegenerate slab is a Ricci flow after the model change (local in
  time from `isRicciFlowOn_modelChanged` on slabs).
* Child (a) `StronglySplitModelTransportStatement E`: strong splitting is unchanged.
* Child (b) `AlmostStaticModelTransportStatement E`: almost staticity is unchanged.
* `splittingRegularityModelTransport_of_children` (**proved**): heat kernel
  (`isEvolvingHeatKernelOn_modelChanged`), Nash entropy (`pointedNashEntropy_modelChanged`) and
  curvature radius (`curvatureRadius_modelChanged`) are already transported; apply the
  canonical assumption on `ModelChanged E M` with the same `Y` and `ε`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open RicciFlow.Geometry.ModelChange
open scoped Topology Manifold ContDiff ENNReal NNReal

universe u uE
namespace RicciFlow.Bamler.Structure

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (a): strong splitting is unchanged by the model change.**

*Why true.* The model change is the identity of points, a smooth diffeomorphism
`modelChangeDiffeomorph` with `modelChangedMetric g = pullbackMetricCross g`. The same maps `y`
work: smoothness on the band composes with that diffeomorphism; the slice Laplacian
(`sliceLaplacian_pullbackCross`, `C²` from smoothness), the gradient inner products
(`gradientFun_pullbackCross` + `pullbackMetricCross_inner`) and the conjugate kernel measures
(the same kernel against `sliceVolume_modelChanged`) are unchanged, so the heat equation, the
Gram error and the normalization are literally the same numbers. -/
def StronglySplitModelTransportStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : KernelFunction M) (T ε r : ℝ) (p : M) (k : ℤ),
    IsStronglySplit g K T ε r p k →
      IsStronglySplit (fun t => modelChangedMetric (g t)) (K : KernelFunction (ModelChanged E M))
        T ε r (p : ModelChanged E M) k

/-- **Child (b): almost staticity is unchanged by the model change.**

*Why true.* The parameter range, radius and time domain are the same data. The Ricci norm
(`metricRicciAt_localPullMetric` + the local `normSq0S` naturality, as in
`AlmostStaticLocalPullback.lean`), the scalar curvature (`metricScalarAt_localPull`) and the
conjugate kernel measures (same kernel, `sliceVolume_modelChanged`) are unchanged pointwise, so
the Ricci energy, the scalar mean and the scalar lower bound are the same numbers. -/
def AlmostStaticModelTransportStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] (D : RealTimeInterval)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (K : KernelFunction M) (T ε r : ℝ) (p : M),
    IsAlmostStatic S K T ε r p →
      IsAlmostStatic (modelChangedSolution S) (K : KernelFunction (ModelChanged E M))
        T ε r (p : ModelChanged E M)

variable {E}

/-- Around each time of an order-connected set `J` that contains a nondegenerate slab there is a
nondegenerate slab inside `J` which is a `J`-neighbourhood of that time. -/
theorem exists_slab_nhdsWithin_of_ordConnected {J : Set ℝ} (hJ : OrdConnected J) {a b : ℝ}
    (hab : a < b) (habJ : Icc a b ⊆ J) {t : ℝ} (ht : t ∈ J) :
    ∃ c d : ℝ, c < d ∧ Icc c d ⊆ J ∧ t ∈ Icc c d ∧ ∃ N ∈ 𝓝 t, J ∩ N ⊆ Icc c d := by
  have ha : a ∈ J := habJ ⟨le_rfl, hab.le⟩
  have hb : b ∈ J := habJ ⟨hab.le, le_rfl⟩
  by_cases h1 : ∃ s ∈ J, s < t
  · obtain ⟨s, hs, hst⟩ := h1
    by_cases h2 : ∃ s' ∈ J, t < s'
    · obtain ⟨s', hs', hts'⟩ := h2
      exact ⟨s, s', hst.trans hts', hJ.out hs hs', ⟨hst.le, hts'.le⟩, Ioo s s',
        Ioo_mem_nhds hst hts', fun z hz => Ioo_subset_Icc_self hz.2⟩
    · push Not at h2
      exact ⟨s, t, hst, hJ.out hs ht, ⟨hst.le, le_rfl⟩, Ioi s, Ioi_mem_nhds hst,
        fun z hz => ⟨hz.2.le, h2 z hz.1⟩⟩
  · push Not at h1
    have h2 : t < b := (h1 a ha).trans_lt hab
    exact ⟨t, b, h2, hJ.out ht hb, ⟨le_rfl, h2.le⟩, Iio b, Iio_mem_nhds h2,
      fun z hz => ⟨h1 z hz.1, hz.2.le⟩⟩

/-- **Model change of a Ricci flow on an order-connected time set** containing a nondegenerate
slab: local in time, from `isRicciFlowOn_modelChanged` on the slabs of
`exists_slab_nhdsWithin_of_ordConnected`. -/
theorem isRicciFlowOn_modelChanged_of_ordConnected {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {J : Set ℝ} (hJ : OrdConnected J) {a b : ℝ}
    (hab : a < b) (habJ : Icc a b ⊆ J) (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g J) :
    RicciFlow.Geometry.Flow.IsRicciFlowOn (fun t => modelChangedMetric (g t)) J := by
  refine ⟨fun q hq => ?_, fun t ht x v w => ?_⟩
  · obtain ⟨c, d, hcd, hsub, hq1, N, hN, hJN⟩ :=
      exists_slab_nhdsWithin_of_ordConnected hJ hab habJ hq.1
    obtain ⟨U, hU, l, hl, heq⟩ :=
      (isRicciFlowOn_modelChanged hcd (hg.mono hsub)).metric_local_extension q ⟨hq1, trivial⟩
    refine ⟨U ∩ (N ×ˢ univ), inter_mem hU (prod_mem_nhds hN univ_mem), l,
      hl.mono inter_subset_left, fun z hz hzJ => heq z hz.1 ⟨hJN ⟨hzJ.1, hz.2.1⟩, trivial⟩⟩
  · obtain ⟨c, d, hcd, hsub, ht1, N, hN, hJN⟩ :=
      exists_slab_nhdsWithin_of_ordConnected hJ hab habJ ht
    have hslab := isRicciFlowOn_modelChanged hcd (hg.mono hsub)
    refine (hslab.equation t ht1 x v w).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨N, hN, fun z hz => hJN ⟨hz.2, hz.1⟩⟩

/-- **Child (i) over (a) and (b).** Apply `CanonicalSplittingRegularity (dim E) Δ` at the same
`Y` to `ModelChanged E M` with the transported solution, the same kernel and the same pole. -/
theorem splittingRegularityModelTransport_of_children
    (hsplit : StronglySplitModelTransportStatement.{u} E)
    (hstatic : AlmostStaticModelTransportStatement.{u} E) :
    SplittingRegularityModelTransportStatement.{u} E := by
  intro Δ hcsr Y
  obtain ⟨ε, hε, H⟩ := hcsr Y
  refine ⟨ε, hε, fun M _ _ _ _ _ D S hD hreg hflow K hK p T r hr hwin hN halt => ?_⟩
  have hlt : splittingStart T ε r < T := by
    unfold splittingStart
    have : 0 < ε⁻¹ * r ^ 2 := mul_pos (inv_pos.2 hε.1) (pow_pos hr 2)
    linarith
  have hflow' := isRicciFlowOn_modelChanged_of_ordConnected hD hlt hwin hflow
  have hK' := isEvolvingHeatKernelOn_modelChanged hK hflow.metric_local_extension
  have hN' : -Y ≤ pointedNashEntropy (modelChangedSolution S).base.metric
      (K : KernelFunction (ModelChanged E M)) (T - r ^ 2) T (p : ModelChanged E M) := by
    exact hN.trans_eq (pointedNashEntropy_modelChanged S.base.metric K (T - r ^ 2) T p).symm
  have halt' := halt.imp (hsplit M S.base.metric K T ε r p _)
    (And.imp (hstatic M D S K T ε r p) (hsplit M S.base.metric K T ε r p _))
  have h := H (ModelChanged E M) D (modelChangedSolution S) hD hreg hflow'
    (K : KernelFunction (ModelChanged E M)) hK' (p : ModelChanged E M) T r hr hwin hN' halt'
  rwa [curvatureRadius_modelChanged] at h

end RicciFlow.Bamler.Structure
