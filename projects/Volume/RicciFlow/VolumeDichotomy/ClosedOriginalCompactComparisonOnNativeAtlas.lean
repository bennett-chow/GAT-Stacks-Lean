/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalForwardMetricAndDensityOnCompacts
import RicciFlow.VolumeDichotomy.ClosedNativeNonterminalDensityMeasure
import RicciFlow.VolumeDichotomy.RegularSliceDistinguishedDensity
/-! # Physical forward embeddings on fixed neighborhoods of compact native sets -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
private local instance {X : Type*} [TopologicalSpace X] (U : Opens X) : MeasurableSpace U := borel U
private local instance {X : Type*} [TopologicalSpace X] (U : Opens X) : BorelSpace U := ⟨rfl⟩

/-- A single regular-slice comparison covers any prescribed compact subset of the native
atlas. Its compact-mass field tests the actual closed kernel on the smooth metric embeddings. -/
theorem original_comparison_covering_compact_native_atlas (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : (P.originalOpenPairs none).times) :
    let n := Module.finrank ℝ E
    let V := P.originalAtlasSliceDomain σ K t n
    let e (x : V) := SliceManifold.toSlice (F := (P.originalOpenPairs none).flow) t.2 x.val
    ∀ [SigmaCompactSpace V] (x : V) (C : Set V), IsCompact C →
      ∃ c : RegularSliceComparison
        ((SliceManifold.metric (P.originalOpenPairs none).flow t n).restrictOpen V) x
        (fun i => P.metric i t) (P.sliceKernel t)
        (fun A => ((P.originalOpenPairs none).conjugate.probability t : Measure _).real (e '' A)),
        C ⊆ c.domain ∧ ∃ o, c.seq = fun i => σ (i+o) := by
  classical
  intro n V e _ x C compact
  let A := P.originalOpenPairs none
  let hI := (P.original_strict_past_setting full conc).ordConnected_times none
  let nontriv := P.originalOpenPairs_nontrivial full none
  let : SigmaCompactSpace (SliceManifold A.flow t n) :=
    SliceManifold.sigmaCompactSpace hI nontriv
  let : BorelSpace (SliceManifold A.flow t n) := ⟨rfl⟩
  let v := SliceManifold.toSlice (F := A.flow) (n := n) t.2
  let g := SliceManifold.metric A.flow t n
  let μ := (A.conjugate.probability t : Measure (A.flow.Slice t))
  let f (y : SliceManifold A.flow t n) := nonterminalDensity hI A.conjugate (y : A.flow.regularPart)
  have posTime : (t : ℝ) < h := (P.originalOpenPairs_times full none).le t.2
  have before : ¬ IsGreatest A.times t := by
    obtain ⟨s,ts,sh⟩ := exists_between posTime
    exact fun last => ts.not_ge (last.2 ((P.originalOpenPairs_times full none).ge sh))
  have emb : MeasurableEmbedding v := SliceManifold.measurableEmbedding_toSlice hI nontriv t.2
  have measure :=
    comap_toSlice_nonterminal_density (F := A.flow) hI nontriv A.conjugate t.2 before n
  obtain ⟨W,o,Φ,contains,dΦ,iΦ,metric,density⟩ :=
    P.original_forward_embeddings_with_metric_and_density full conc σ hσ K t
      (insert x C) (compact.insert x) (insert_nonempty x C)
  let : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) W
  let seq (i : ℕ) := σ (i+o)
  have hseq : StrictMono seq := hσ.comp (fun _ _ hlt => Nat.add_lt_add_right hlt o)
  let fW (w : W) := nonterminalDensity hI A.conjugate ⟨t,e w.val⟩
  have ev : MeasurableEmbedding e :=
    emb.comp (V.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel V))
  have restricted : μ.comap e = (riemannianVolumeMeasure (𝓡 n) V (g.restrictOpen V)).withDensity
      (fun y => ENNReal.ofReal (f y.val)) :=
    comap_chart_density_on_open g V μ emb (fun y => ENNReal.ofReal (f y)) measure
  let c := RegularSliceComparison.of_density (g.restrictOpen V) x W (contains (mem_insert x C))
    (fun i => P.metric i t) (P.sliceKernel t) seq hseq Φ dΦ iΦ metric (P.sliceKernelDensity t) fW
    (fun i => P.sliceKernel_eq_withDensity posTime (seq i))
    ((P.eventually_continuous_sliceKernelDensity posTime seq hseq).mono fun i ci =>
      ci.comp (dΦ i).contMDiff.continuous)
    (tendstoLocallyUniformly_iff_forall_isCompact.mpr density) μ e
    (ev.comp (W.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel W))) (by
      let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
        (isSigmaCompact_of_isOpen (𝓡 n) W.isOpen)
      have h := comap_chart_density_on_open (g.restrictOpen V) W μ ev
        (fun y => ENNReal.ofReal (f y.val)) restricted
      convert h using 2
      funext w
      exact congrArg (fun z : A.flow.SpaceTime =>
        ENNReal.ofReal (nonterminalDensity hI A.conjugate z))
        (SliceManifold.mk_toSlice t.2 w.val.val))
  exact ⟨c,fun y hy => contains (mem_insert_of_mem x hy),o,rfl⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
