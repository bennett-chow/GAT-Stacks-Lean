/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalSharpHeatOnStableAtlas
import RicciFlow.VolumeDichotomy.ClosedIntrinsicDistanceFromSupportedTests

/-! # The intrinsic metric on future-continuous slices of the original atlas -/

noncomputable section
open Set Function Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open Bamler Bamler.SmoothFlow Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology Manifold ContDiff NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

private theorem integral_divided_extension {A B : Type*} [MeasurableSpace B] (e : A → B)
    (he : Injective e) (v : A → ℝ) (c : ℝ) (μ : Measure B) :
    (∫ z, e.extend (fun x => v x / c) (fun _ => 0) z ∂μ) =
      (∫ z, e.extend v 0 z ∂μ) / c := by
  have scaled : e.extend (fun x => v x / c) (fun _ => 0) = fun z => e.extend v 0 z / c := by
    funext z
    by_cases hz : z ∈ range e
    · obtain ⟨x,rfl⟩ := hz
      rw [he.extend_apply,he.extend_apply]
    · simp only [Function.extend_apply' _ _ _ hz,Pi.zero_apply,zero_div]
  rw [scaled,MeasureTheory.integral_div]

/-- The same stable atlas that carries the actual heat kernels realizes the ambient
distance on each future-continuous strictly earlier slice. This includes pairs
of points outside any one prescribed chart. -/
theorem original_intrinsic_distance_on_stable_atlas
    (full : Q.times = Iic h) (hdim : Module.finrank ℝ E = 4) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let F := (P.originalOpenPairs none).flow
    let conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ hH
    (∀ κ : ℕ → ℕ, StrictMono κ → P.originalSelectedSmoothLocus full conc (σ ∘ κ) =
      P.originalSelectedSmoothLocus full conc σ) →
    (∀ z ∈ P.originalSelectedSmoothLocus full conc σ, ∃ i, ∃ w : (K i).lim.Carrier,
      ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
        (K i).lim.toSpaceTime (w, ⟨_, interior_subset ht⟩) = z) →
    (∀ a : Iio h, let t : Q.times := ⟨a,full.ge (mem_Iic.mpr a.2.le)⟩
      (Q.conjugate.probability t : Measure (Q.flow.Slice t))
        (⋃ j : {i // (a : ℝ) ∈ interior (K i).lim.times},
          range ((K j.val).lim.slice ⟨a, interior_subset j.property⟩)) = 1) →
    ∀ s : Iio h,
      let τ : Q.times := ⟨s,full.ge (mem_Iic.mpr s.2.le)⟩
      let τo : (P.originalOpenPairs none).times := ⟨s,s.2,τ.2⟩
      let V := P.originalAtlasSliceDomain σ K s 4
      let g := (SliceManifold.metric F s 4).restrictOpen V
      let e (x : V) := SliceManifold.toSlice (F := F) τo.2 x.val
      Q.flow.IsFutureContinuousAt τ → ∀ [SigmaCompactSpace V] (q y : V),
        riemannianEDistOf g q y = edist (e q) (e y) := by
  classical
  intro F conc stable covers mass s τ τo V g e future _ q y
  refine le_antisymm ?_ ((SliceManifold.edist_toSlice_le_riemannianEDistOf τo.2 q.val y.val).trans
    (riemannianEDistOf_le_restrictOpen _ V q y))
  obtain ⟨T,hs,hT⟩ := exists_between (show s.val < h from s.property)
  let endTime : Q.times := ⟨T,full.ge (mem_Iic.mpr hT.le)⟩
  let pole := Classical.choice (Q.nonempty_slice ⟨h,full.ge (mem_Iic.mpr le_rfl)⟩)
  obtain ⟨t,between,cv,sharp⟩ := P.original_sharp_heat_on_full_atlas full hdim hpole hH h17
    hthree σ hσ K stable covers mass pole s T hs hT
  have emb : _root_.Topology.IsOpenEmbedding e := (SliceManifold.isOpenEmbedding_toSlice_of_ne_zero
    (F := F) τo.2 (by decide : 4 ≠ 0)).comp V.isOpenEmbedding'
  have supp (z : V) : e z ∈ Q.flow.sliceSupport τ := Q.sliceSupport_eq_univ τ ▸ mem_univ _
  apply closedSlice_intrinsic_distance_le_of_later_kernel_comparison g Q.flow hH τ endTime hs
    future t (fun n => (between n).1.le) (fun n => (between n).2.le) cv
    (Classical.choice (Q.nonempty_slice endTime)) e emb q y (supp q) (supp y)
  intro R δ hδ v sv bounded inside slope f
  obtain ⟨B,bound⟩ := bounded
  have pos : 0 < 1 + δ := by linarith
  let l : ℝ≥0 := ⟨1 + δ,pos.le⟩
  refine .of_forall fun n a b => ?_
  have estimate := (sharp q R v l B sv pos ((abs_nonneg _).trans (bound q)) bound inside slope
    n (between n).1).dist_le_mul a b
  rw [Real.dist_eq] at estimate
  let e₀ : V → Q.flow.Slice τ := e
  have rescale (c : Q.flow.Slice (t n)) :
      (∫ z, f z ∂Q.flow.kernel τ (t n) (between n).1.le c) =
        (∫ z, e₀.extend v 0 z ∂Q.flow.kernel τ (t n) (between n).1.le c) / (1+δ) :=
    integral_divided_extension e₀ emb.injective v (1+δ) _
  rw [rescale a,rescale b,← sub_div,abs_div,abs_of_pos pos]
  exact (div_le_iff₀ pos).mpr (estimate.trans_eq (mul_comm _ _))

/-- On a future-continuous limit, choose the original chart family before
the time, pole, or two regular points. It is dense in each metric slice,
preserves the entire intrinsic distance, and carries every later kernel. -/
theorem exists_original_isometric_atlas_of_full_heat_mass
    (full : Q.times = Iic h) (hdim : Module.finrank ℝ E = 4) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4)) (future : Q.flow.IsFutureContinuous)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    ∃ (σ : ℕ → ℕ) (_ : StrictMono σ) (ι : Type) (_ : Countable ι)
      (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅),
      (∀ i j, TransitionsTendstoId (K i) (K j)) ∧ (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧
      (∀ i, TimewiseTendsto (K i)) ∧ ∀ s : Iio h,
        let τ : Q.times := ⟨s,full.ge (mem_Iic.mpr s.2.le)⟩
        let τo : (P.originalOpenPairs none).times := ⟨s,s.2,τ.2⟩
        let F := (P.originalOpenPairs none).flow
        let V := P.originalAtlasSliceDomain σ K s 4
        let g := (SliceManifold.metric F s 4).restrictOpen V
        let e (x : V) := SliceManifold.toSlice (F := F) τo.2 x.val
        DenseRange e ∧ (∀ q y : V, riemannianEDistOf g q y = edist (e q) (e y)) ∧
          (Q.conjugate.probability τ : Measure (Q.flow.Slice τ)) (range e) = 1 ∧
          ∀ (t : Q.times) (hst : τ < t) (a : Q.flow.Slice t),
            Q.flow.kernel τ t hst.le a (range e) = 1 := by
  let conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ hH
  obtain ⟨σ,hσ,ι,hι,K,stable,cover,tr,hk,tw,mass⟩ :=
    P.exists_original_stable_covering_atlas_of_full_mass hdim full hpole hH h17 hthree
  refine ⟨σ,hσ,ι,hι,K,tr,hk,tw,?_⟩
  intro s τ τo F V g e
  let : SecondCountableTopology (SliceManifold F s 4) := SliceManifold.secondCountableTopology
    ((P.original_strict_past_setting full conc).ordConnected_times none)
    (P.originalOpenPairs_nontrivial full none)
  let : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) V
  let : SigmaCompactSpace V := inferInstance
  have dist := P.original_intrinsic_distance_on_stable_atlas full hdim hpole hH h17 hthree
    σ hσ K stable cover (fun a => (mass a).1) s (future τ)
  let μ := (Q.conjugate.probability τ : Measure (Q.flow.Slice τ))
  let : IsProbabilityMeasure μ := (Q.conjugate.probability τ).property
  let : μ.IsOpenPosMeasure := (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr (Q.fullSupport τ)
  have img := P.original_atlas_slice_range σ K τo hdim
  have hit : μ (range e) = 1 := (congrArg μ img).trans (mass s).1
  have op : IsOpen (range e) := ((SliceManifold.isOpenEmbedding_toSlice_of_ne_zero
    (F := F) τo.2 (by decide : 4 ≠ 0)).comp V.isOpenEmbedding').isOpen_range
  have conull : range e ∈ ae μ :=
    (mem_ae_iff_prob_eq_one (μ := μ) (s := range e) op.measurableSet).mpr hit
  exact ⟨μ.dense_of_ae conull,dist,hit,
    fun t hst a => (congrArg (Q.flow.kernel τ t hst.le a) img).trans ((mass s).2 t hst a)⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
