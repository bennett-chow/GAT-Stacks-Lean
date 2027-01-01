/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClassicalSmoothBlowup
import RicciFlow.VolumeDichotomy.ComponentMetricComparison
import DifferentialGeometry.Analysis.Calculus.MapConvergence.LocalGerm
import DifferentialGeometry.Topology.ConnectedExhaustion

/-! # A connected closed source for the same pointed smooth blow-up -/

noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy.ClassicalSmoothCanonicalBlowup

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}

/-- The comparison maps into one clopen component agree with the original maps on a
connected exhaustion of the pointed model. Their Gram coefficients use the same closed
flow, scales, and poles along one subsequence, on every finite ancient time slab. -/
theorem exists_connected_presentation (B : ClassicalSmoothCanonicalBlowup (N := N) hn o) :
    ∃ (U : TopologicalSpace.Opens N) (hc : IsCompact (univ : Set U)),
      letI : CompactSpace U := ⟨hc⟩
      ∃ (C : ClassicalSmoothCanonicalBlowup (N := U) hn o) (j : ℕ → ℕ),
        ConnectedSpace U ∧ IsClopen (U : Set N) ∧ StrictMono j ∧
        HEq C.source.flow (solutionOnRestrictOpen B.source.flow U) ∧
        (∀ k, C.source.time k = B.source.time (j k) ∧
          C.source.scale k = B.source.scale (j k) ∧ (C.source.point k : N) = B.source.point (j k)) ∧
        ∀ k x, x ∈ (C.map k).source → (C.map k x : N) = B.map (j k) x := by
  classical
  obtain ⟨U,j,hc,clopen,connected,mono,poles,solves⟩ :=
    exists_connected_closed_source_component B.source
  let : CompactSpace U := ⟨hc⟩
  let nonempty : Nonempty U := ⟨⟨_,poles 0⟩⟩
  let S : ClosedBlowupSource (E := E) (N := U) := {
    dimension := B.source.dimension
    closed := hc
    T := B.source.T
    T_pos := B.source.T_pos
    flow := solutionOnRestrictOpen B.source.flow U
    isSolution := solves
    time := B.source.time ∘ j
    time_mem := fun k => B.source.time_mem (j k)
    time_mono := B.source.time_mono.comp mono.monotone
    time_limit := B.source.time_limit.comp mono.tendsto_atTop
    scale := B.source.scale ∘ j
    scale_pos := fun k => B.source.scale_pos (j k)
    scale_limit := B.source.scale_limit.comp mono.tendsto_atTop
    point := fun k => ⟨_,poles k⟩
    curvature_blowup := by
      simpa only [sourceRmNormSq_restrictOpen, Function.comp_def] using
        B.source.curvature_blowup.comp mono.tendsto_atTop }
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  have exhaustion : ExhaustsByOpen (fun k => (B.map k).source) := by
    refine ⟨fun k => (B.map k).open_source, fun k => B.increasing (Nat.le_succ k), ?_⟩
    intro K hK
    obtain ⟨k,sub⟩ := hK.elim_directed_cover _ (fun k => (B.map k).open_source)
      (fun x _ => mem_iUnion.mpr (B.covers x)) B.increasing.directed_le
    exact ⟨k,fun i hi => sub.trans (B.increasing hi)⟩
  let D (k : ℕ) := connectedComponentIn (B.map (j k)).source o
  have domains : ExhaustsByOpen D := (exhaustion.comp_subseq mono).connectedComponentIn o
  have base (k : ℕ) : o ∈ D k := mem_connectedComponentIn (B.base_mem (j k))
  have sub (k : ℕ) : D k ⊆ (B.map (j k)).source := connectedComponentIn_subset _ _
  have into (k : ℕ) : (B.map (j k) : M → N) '' D k ⊆ U :=
    (comparison_image_subset_pole_component _ isPreconnected_connectedComponentIn
      (sub k) (base k)).trans (clopen.connectedComponent_subset (B.pointed (j k) ▸ poles k))
  let raw (k : ℕ) := componentComparisonMap (B.map (j k)) U nonempty
  let ψ (k : ℕ) := DifferentialGeometry.Topology.PartialDiffeomorph.restrict (raw k)
    (D k) (domains.isOpen k)
  have src (k : ℕ) : (ψ k).source = D k := by
    change (raw k).source ∩ D k = D k
    apply inter_eq_right.mpr
    intro x hx
    exact (mem_componentComparisonMap_source _ _ _ _).mpr
      ⟨sub k hx, into k (mem_image_of_mem _ hx)⟩
  have agrees (k : ℕ) (x : M) (hx : x ∈ D k) : (ψ k x : N) = B.map (j k) x :=
    componentComparisonMap_coe _ _ _ (into k (mem_image_of_mem _ hx))
  have covers (p : M) : ∃ k, p ∈ D k := by
    obtain ⟨k,hk⟩ := domains.subset {p} isCompact_singleton
    exact ⟨k,hk k le_rfl (mem_singleton p)⟩
  have gram (k : ℕ) (p : M) (a b : Fin (Module.finrank ℝ E)) (w : ℝ × E)
      (hw : (extChartAt 𝓘(ℝ, E) p).symm w.2 ∈ D k) :
      S.comparisonGram ψ k p a b w = B.source.comparisonGram B.map (j k) p a b w := by
    let m := B.source.flow.base.metric (B.source.time (j k) + w.1 / B.source.scale (j k))
    let factor := B.source.scale (j k)
    have scaled : scaleMetric factor (B.source.scale_pos _) (m.restrictOpen U) =
        (scaleMetric factor (B.source.scale_pos _) m).restrictOpen U := by
      apply SmoothRiemannianMetric.ext_inner
      intro x v z
      rfl
    unfold ClosedBlowupSource.comparisonGram
    change (scaleMetric factor (B.source.scale_pos _) (m.restrictOpen U)).inner _ _ _ = _
    rw [scaled]
    exact componentComparisonMap_metric_inner (B.map (j k)) U nonempty
      (scaleMetric factor (B.source.scale_pos _) m) (sub k hw) (into k (mem_image_of_mem _ hw)) _ _
  refine ⟨U,hc,⟨S,ψ,?_,?_,?_,?_,?_⟩,j,connected,clopen,mono,HEq.rfl,
    fun _ => ⟨rfl,rfl,rfl⟩,fun k x hx => agrees k x ((src k) ▸ hx)⟩
  · intro a b hab
    simpa only [src] using domains.monotone hab
  · intro p
    simpa only [src] using covers p
  · intro k
    simpa only [src] using base k
  · intro k
    exact Subtype.ext ((agrees k o (base k)).trans (B.pointed (j k)))
  · intro A hA p
    obtain ⟨V,hV,hp,inTarget,smooth,limit⟩ := B.smooth_limit A hA p
    obtain ⟨k,hk⟩ := covers p
    let e := extChartAt 𝓘(ℝ, E) p
    let W := V ∩ (e.target ∩ e.symm ⁻¹' D k)
    have hopen : IsOpen W := hV.inter
      ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) p).isOpen_inter_preimage
        (isOpen_extChartAt_target p) (domains.isOpen k))
    have sameGerm (l : ℕ) (hl : k ≤ l) (a b : Fin (Module.finrank ℝ E)) (w : ℝ × E)
        (hw : w.2 ∈ W) :
        S.comparisonGram ψ l p a b =ᶠ[𝓝 w] B.source.comparisonGram B.map (j l) p a b := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hopen.mem_nhds hw)]
        with z hz
      exact gram l p a b z (domains.monotone hl hz.2.2)
    refine ⟨W,hopen,⟨hp,inTarget hp,?_⟩,fun _ hz => hz.2.1,?_,?_⟩
    · change e.symm (e p) ∈ D k
      simpa only [e, extChartAt_to_inv] using hk
    · filter_upwards [mono.tendsto_atTop.eventually smooth, eventually_ge_atTop k]
        with l hs hl a b w hw
      exact (hs a b w ⟨hw.1,hw.2.1⟩).congr_of_eventuallyEq (sameGerm l hl a b w hw.2)
    · intro a b
      have cv : MapCInfConvergenceOnCompacts (Icc A 0 ×ˢ W)
          (fun l => B.source.comparisonGram B.map (j l) p a b) _ :=
        fun K hK subK => (limit a b).comp_subseq mono K hK
          (subK.trans (prod_mono Subset.rfl inter_subset_left))
      apply cv.congr_eventually_germ _ (fun _ _ => Filter.EventuallyEq.rfl)
      intro K _ subK
      filter_upwards [eventually_ge_atTop k] with l hl w hw
      exact sameGerm l hl a b w (subK hw).2

end RicciFlow.VolumeDichotomy.ClassicalSmoothCanonicalBlowup
