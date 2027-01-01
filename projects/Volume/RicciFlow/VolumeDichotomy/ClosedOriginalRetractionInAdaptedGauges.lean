/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalEuclideanInverseComparison
import RicciFlow.VolumeDichotomy.ClosedOriginalWholeAtlasIsometry
import RicciFlow.VolumeDichotomy.ClosedRegularSliceAdaptedRetractionJets
import RicciFlow.VolumeDichotomy.ClosedRegularSliceCoordinateMassComparison

/-! # Adapted coordinate jets for one physical retraction on all prescribed charts -/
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

/-- Every prescribed chart reads the same physical retraction. In gauges determined by its
limiting chart, the retraction converges to the identity in every derivative on a fixed
neighborhood, and is eventually an injective local diffeomorphism there. -/
theorem original_retracted_jets_on_prescribed_charts (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : (P.originalOpenPairs none).times) :
    let n := Module.finrank ℝ E
    let V := P.originalAtlasSliceDomain σ K t n
    let e (x : V) := SliceManifold.toSlice (F := (P.originalOpenPairs none).flow) t.2 x.val
    ∀ [SigmaCompactSpace V] (C : Set V), IsCompact C → C.Nonempty →
    ∃ W : Opens V, C ⊆ W ∧ ∃ off : ℕ, ∀ θ : ℕ → ℕ, StrictMono θ → (∀ i, off ≤ θ i) →
    ∃ π : ℕ → N → V, ∀ (j : ι) (ht : t.val ∈ interior (K j).lim.times)
      (a : ℕ → (K j).lim.Carrier → N),
      (∀ᶠ i in atTop, ∃ hi : t.val ∈ ((K j).chart (θ i)).times, ∀ x,
        a i x = (((K j).chart (θ i)).slice ⟨t,hi⟩ ((K j).toCarrier (θ i) x)).val) →
      (∀ i, ContMDiff (𝓡 (K j).lim.dim) 𝓘(ℝ, E) ∞ (a i)) →
      ∀ p : (K j).lim.Carrier, (K j).lim.slice ⟨t,interior_subset ht⟩ p ∈ e '' (W : Set V) →
        (let c := extChartAtPartialDiffeomorph (𝓡 (K j).lim.dim) ∞ p
         ∃ (D : PartialDiffeomorph (𝓡 n) (𝓡 (K j).lim.dim) V
              (EuclideanSpace ℝ (Fin (K j).lim.dim)) ∞)
           (B : Set (EuclideanSpace ℝ (Fin (K j).lim.dim))) (o : ℕ),
           IsOpen B ∧ c p ∈ B ∧ B ⊆ c.target ∧ B ⊆ D.target ∧
           (∀ z ∈ B, D.symm z ∈ W ∧ e (D.symm z) =
             (K j).lim.slice ⟨t,interior_subset ht⟩ (c.symm z)) ∧
           (∀ i z, z ∈ B → π (i+o) (a (i+o) (c.symm z)) ∈ D.source) ∧
           (∀ i, ContDiffOn ℝ ∞ (fun z => D (π (i+o) (a (i+o) (c.symm z)))) B) ∧
           MapCInfConvergenceOnCompacts B (fun i z => D (π (i+o) (a (i+o) (c.symm z)))) id) ∧
        (∃ U : Set (K j).lim.Carrier, IsOpen U ∧ p ∈ U ∧ ∀ᶠ i in atTop,
          IsLocalDiffeomorphOn (𝓡 (K j).lim.dim) (𝓡 n) ∞ (π i ∘ a i) U ∧ InjOn (π i ∘ a i) U) ∧
        ∀ k : ℕ → ℕ, StrictMono k → ∀ x : ℕ → (K j).lim.Carrier, Tendsto x atTop (𝓝 p) →
          Tendsto (fun i => e (π (k i) (a (k i) (x i)))) atTop
            (𝓝 ((K j).lim.slice ⟨t,interior_subset ht⟩ p)) := by
  intro n V e _ C cC occupied
  obtain ⟨m,f,W,T,q,inc,sm,sq,retr,off,rows⟩ :=
    P.original_euclidean_inverse_comparison_on_compact_atlas full conc σ hσ K t C cC occupied
  refine ⟨W,inc,off,?_⟩
  intro θ hθ deep
  obtain ⟨u,su,limits⟩ := rows θ hθ deep
  refine ⟨fun i => q ∘ u i,?_⟩
  intro j ht a row sa p inside
  obtain ⟨b,db,_,_,ident⟩ := P.original_whole_chart_in_native_slice σ K t j ht p
  let A := (K j).lim.slice ⟨t,interior_subset ht⟩
  have emb : Topology.IsEmbedding e := (SliceManifold.isOpenEmbedding_toSlice_of_ne_zero
    (F := (P.originalOpenPairs none).flow) t.2 (NeZero.ne n)).isEmbedding.comp
    V.isOpen.isOpenEmbedding_subtypeVal.isEmbedding
  obtain ⟨w,hw,eq⟩ := inside
  have bp : b p ∈ W := (emb.injective (eq.trans (ident p).symm)) ▸ hw
  have same (l : Fin m) : e.extend (f l) 0 ∘ A = f l ∘ b := by
    funext x
    change e.extend (f l) 0 (A x) = f l (b x)
    change e.extend (f l) 0 ((K j).lim.slice ⟨t,interior_subset ht⟩ x) = _
    rw [← ident x,emb.injective.extend_apply]
  have jets l := limits (K j) ht a row sa p l
  have conv l : MapCInfConvergenceOnCompacts (extChartAt (𝓡 (K j).lim.dim) p).target
      (fun i => scalarOnE (I := 𝓡 (K j).lim.dim) p (fun y => u i (a i y) l))
      (scalarOnE (I := 𝓡 (K j).lim.dim) p (f l ∘ b)) := by
    rw [← same]
    exact jets l
  let v (y : (K j).lim.Carrier) := WithLp.toLp 2 (fun l => f l (b y))
  have near : ∀ᶠ y in 𝓝 p, v y ∈ T ∧ q (v y) = b y :=
    (db.contMDiff.continuous.continuousAt.eventually (W.isOpen.mem_nhds bp)).mono
      fun y hy => retr (b y) hy
  have sf l := (sm l).1.comp db.contMDiff
  constructor
  · let c := extChartAtPartialDiffeomorph (𝓡 (K j).lim.dim) ∞ p
    obtain ⟨D,B,o,op,inside,target,read,land,smooth,backward⟩ :=
      closedRegularSlice_adapted_jets_of_coordinate_observations
        (fun i => u i ∘ a i) (fun l => f l ∘ b) (fun i => (su i).comp (sa i)) sf
        T.isOpen q sq b p (db p) near conv
    let U := B ∩ c.symm ⁻¹' (b ⁻¹' (W : Set V))
    have oU : IsOpen U := (c.contMDiffOn_invFun.continuousOn.mono target).isOpen_inter_preimage
      op (W.isOpen.preimage db.contMDiff.continuous)
    have atp : c.symm (c p) = p := c.left_inv (mem_extChartAt_source p)
    have center : b (c.symm (c p)) ∈ W := atp.symm ▸ bp
    have inTarget : U ⊆ D.target := by
      intro z hz
      obtain ⟨src,eq⟩ := read z hz.1
      exact eq ▸ D.map_source src
    refine ⟨D,U,o,oU,⟨inside,center⟩,inter_subset_left.trans target,inTarget,?_,
      (fun i z hz => land i z hz.1),(fun i => (smooth i).mono inter_subset_left),
      (fun K hK h => backward K hK (h.trans inter_subset_left))⟩
    intro z hz
    obtain ⟨src,eq⟩ := read z hz.1
    have inv : D.symm z = b (c.symm z) :=
      (congrArg D.symm eq).symm.trans (D.left_inv src)
    rw [inv]
    exact ⟨hz.2,ident _⟩
  · obtain ⟨U,op,hp,late⟩ := closedRegularSlice_local_inverse_from_coordinate_jets
      (fun i => u i ∘ a i) (fun l => f l ∘ b) (fun i => (su i).comp (sa i)) sf
      T.isOpen q sq b p (db p) near conv
    refine ⟨⟨U,op,hp,late.mono fun _ hi => hi.2⟩,?_⟩
    intro k hk x hx
    have lim := closedChart_euclidean_observations_at_moving_points (fun i => u i ∘ a i)
      (fun l => f l ∘ b) sf p conv k hk x hx
    have atp := near.self_of_nhds
    have recover := emb.continuous.continuousAt.tendsto.comp
      ((sq.continuousOn.continuousAt (T.isOpen.mem_nhds atp.1)).tendsto.comp lim)
    change Tendsto _ atTop (𝓝 (e (q (v p)))) at recover
    rw [atp.2] at recover
    have samePoint : e (b p) = A p := ident p
    rwa [samePoint] at recover

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
