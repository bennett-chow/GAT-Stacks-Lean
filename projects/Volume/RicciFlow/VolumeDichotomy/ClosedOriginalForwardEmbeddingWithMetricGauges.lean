/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalSmoothRetractionOnFiniteCores
import RicciFlow.VolumeDichotomy.ClosedRegularSliceForwardFromPhysicalCores
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus

/-! # Physical forward embeddings on fixed neighborhoods of compact native sets -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The actual chart metrics, inverse-coordinate gauges and common forward maps use
the same finite cores and offsets. Every nonempty compact subset of the original smooth
atlas has a fixed open neighborhood with a smooth embedding into each sufficiently late
original closed row.
All the embeddings invert one physical retraction per row, and their images lie inside
the interiors of the same finite collection of compact prescribed chart cores. -/
theorem original_forward_embedding_with_metric_gauges (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : (P.originalOpenPairs none).times) :
    let n := Module.finrank ℝ E
    let V := P.originalAtlasSliceDomain σ K t n
    let e (x : V) := SliceManifold.toSlice (F := (P.originalOpenPairs none).flow) t.2 x.val
    ∀ [SigmaCompactSpace V] (C : Set V), IsCompact C → C.Nonempty →
    ∃ (Z : Finset C) (j : Z → ι) (ht : ∀ k, t.val ∈ interior (K (j k)).lim.times)
      (S : ∀ k, Set (K (j k)).lim.Carrier) (o : ℕ) (a : ∀ k, ℕ → (K (j k)).lim.Carrier → N)
      (π : ℕ → N → V) (W : Opens V) (b : ∀ k, (K (j k)).lim.Carrier → V)
      (db : ∀ k, IsLocalDiffeomorph (𝓡 (K (j k)).lim.dim) (𝓡 n) ∞ (b k))
      (da : ∀ k i, IsLocalDiffeomorph (𝓡 (K (j k)).lim.dim) 𝓘(ℝ, E) ∞ (a k i)),
      C ⊆ W ∧ C ⊆ ⋃ k, b k '' interior (S k) ∧ (∀ k, IsCompact (S k)) ∧
      (∀ k, Injective (b k) ∧
        localPullMetric ((SliceManifold.metric (P.originalOpenPairs none).flow t n).restrictOpen V)
          (b k) (db k) = (K (j k)).lim.metric t ∧
        ∀ y, e (b k y) = (K (j k)).lim.slice ⟨t,interior_subset (ht k)⟩ y) ∧
      (∀ k, MetricCInfConvergenceOnCompacts (fun i => localPullMetric (P.metric (σ (i+o)) t)
        (a k i) (da k i)) ((K (j k)).lim.metric t) ((K (j k)).lim.metric t)) ∧
      (∀ k x, x ∈ S k → HasPhysicalRetractionGauge (d := (K (j k)).lim.dim) (n := n)
        e (e ∘ b k) π (a k) x) ∧
      (∀ k i, ∃ hi : t.val ∈ ((K (j k)).chart (i+o)).times, ∀ x,
        a k i x = (((K (j k)).chart (i+o)).slice ⟨t,hi⟩ ((K (j k)).toCarrier (i+o) x)).val) ∧
      (∀ k, TendstoUniformlyOn (fun i x => e (π i (a k i x)))
        ((K (j k)).lim.slice ⟨t,interior_subset (ht k)⟩) atTop (S k)) ∧
      ∀ᶠ i in atTop, ∃ Φ : W → N, IsLocalDiffeomorph (𝓡 n) 𝓘(ℝ, E) ∞ Φ ∧ Injective Φ ∧
        (∀ x : W, Φ x ∈ ⋃ k, a k i '' interior (S k) ∧ π i (Φ x) = x) ∧
        ∀ k y, y ∈ S k → ∀ x : W, π i (a k i y) = x → Φ x = a k i y := by
  classical
  intro n V e _ C compact occupied
  let : LocallyPathConnectedSpace V := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin n)) V
  let : Nonempty N := ⟨P.pole 0⟩
  have emb : Topology.IsEmbedding e :=
    (SliceManifold.isOpenEmbedding_toSlice_of_ordConnected (F := (P.originalOpenPairs none).flow)
      (n := n) ((P.original_strict_past_setting full conc).ordConnected_times none)
      (P.originalOpenPairs_nontrivial full none) t.2).isEmbedding.comp
        _root_.Topology.IsEmbedding.subtypeVal
  have each (x : C) : ∃ (j : ι) (ht : t.val ∈ interior (K j).lim.times)
      (p : (K j).lim.Carrier) (b : (K j).lim.Carrier → V) (S : Set (K j).lim.Carrier),
      ∃ db : IsLocalDiffeomorph (𝓡 (K j).lim.dim) (𝓡 n) ∞ b, Injective b ∧
      localPullMetric ((SliceManifold.metric (P.originalOpenPairs none).flow t n).restrictOpen V)
        b db = (K j).lim.metric t ∧
      (∀ y, e (b y) = (K j).lim.slice ⟨t,interior_subset ht⟩ y) ∧ IsCompact S ∧
      p ∈ interior S ∧ b p = x.val := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp x.val.property
    obtain ⟨ht,ht'⟩ := mem_iUnion.mp hj
    obtain ⟨hn,p,hp⟩ := mem_iUnion.mp ht'
    obtain ⟨b,db,ib,met,idn⟩ := P.original_whole_chart_in_native_slice σ K t j ht p
    let : LocallyCompactSpace (K j).lim.Carrier :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (K j).lim.dim)) _
    obtain ⟨S,cS,nh⟩ := exists_compact_mem_nhds p
    refine ⟨j,ht,p,b,S,db,ib,met,idn,cS,mem_interior_iff_mem_nhds.mpr nh,emb.injective ?_⟩
    exact (idn p).trans
      (congrArg (SliceManifold.toSlice (F := (P.originalOpenPairs none).flow) t.2) hp)
  choose j ht p b S db ib met ident cS inp bp using each
  obtain ⟨Z,cov⟩ := compact.elim_nhds_subcover' (fun x hx => b ⟨x,hx⟩ '' interior (S ⟨x,hx⟩))
    (fun x hx => ((db ⟨x,hx⟩).isOpenMap _ isOpen_interior).mem_nhds
      ⟨p ⟨x,hx⟩,inp ⟨x,hx⟩,bp ⟨x,hx⟩⟩)
  have cover : C ⊆ ⋃ k : Z, b k.val '' interior (S k.val) := by
    intro x hx
    obtain ⟨z,hz,hit⟩ := mem_iUnion₂.mp (cov hx)
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,hit⟩
  obtain ⟨x,hx⟩ := occupied
  obtain ⟨k,y,hy,_⟩ := mem_iUnion.mp (cover hx)
  obtain ⟨o,a,π,physical,da,metric,gauge,position,geom⟩ :=
    P.original_smooth_retraction_on_finite_cores full conc σ hσ K t (fun k : Z => j k.val)
    (fun k => ht k.val) (fun k => p k.val)
    (fun k => S k.val) (fun k => cS k.val) ⟨k,y,interior_subset hy⟩
  obtain ⟨W,inc,late⟩ := closedRegularSlice_forward_embedding_of_physical_cores e emb C compact
    (fun k : Z => S k.val) (fun k => cS k.val) (fun k => b k.val)
    (fun k => (db k.val).contMDiff.continuous.continuousOn) (fun k => (ib k.val).injOn)
    cover a da π (fun k => by
      simpa only [Function.comp_def,ident] using position k) geom
  refine ⟨Z,(fun k => j k.val),(fun k => ht k.val),(fun k => S k.val),o,a,π,W,
    (fun k => b k.val),(fun k => db k.val),da,inc,cover,(fun k => cS k.val),
    (fun k => ⟨ib k.val,met k.val,ident k.val⟩),metric,?_,physical,position,late⟩
  intro k x hx
  have eq : e ∘ b k.val = (K (j k.val)).lim.slice ⟨t,interior_subset (ht k.val)⟩ :=
    funext (ident k.val)
  exact eq.symm ▸ gauge k x hx

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
