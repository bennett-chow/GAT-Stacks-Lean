/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingIntervalHeat
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingTopology
import RicciFlow.Bamler.MetricFlow.RestrictionTopology

/-!
# The natural topology of the evolving metric flow over an arbitrary interval of times

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
last assertion, evolving case ("if `I` is left-open, the natural topology of the metric flow
agrees with the product topology on `M × I`"), for the metric flow
`evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf` of a super Ricci flow over an arbitrary
order-connected set of times `J`, e.g. `(a, b]` with `g` not extending to `a`, or `(-∞, 0]`. The
hypotheses are those of the first assertion over `J` (`SmoothFlowEvolvingInterval`).

The natural topology (journal Definition 3.32) is defined on all of space-time at once. It is
glued from the slab theorem `evolvingSpaceTimeHomeomorph` (`SmoothFlowEvolvingTopology`) along
windows:
- `exists_window_of_ordConnected`: around each time `t₀ ∈ J` with an earlier time `s ∈ J`, an
  open `U ∋ t₀` cuts out a window `J ∩ U ⊆ (s, d]` of a compact slab `[s, d] ⊆ J`, all of whose
  times are left-accumulation times of the window;
- on the window, the restriction of the interval flow is the slab flow
  (`evolvingMetricFlowOfSuperRicciFlowOn_restrict`), and the natural topology of the restriction
  is the subspace topology of the open set of space-time points with times in `U`
  (`MetricFlow.restrictSpaceTimeHomeomorph`).

Main result: `evolvingIntervalSpaceTimeHomeomorph`, a homeomorphism from the space-time of the
flow over `J` with its natural topology to `M × J` with the product topology, sending `(t, x)` to
`(x, t)`, when every time of `J` is a left-accumulation time of `J` (for an interval: `J` has no
least element). Continuity of the map to `M × J` holds for every order-connected `J`
(`continuous_evolvingIntervalSpaceTimeToProd`).
-/

open Set Filter Function MeasureTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval MetricFamilySmoothOn)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.SmoothFlow

universe u

/-- **Windows of an order-connected set of times.** Let `t₀ ∈ J` have an earlier time `s ∈ J`.
Then an open set `U ∋ t₀` cuts out of `J` a window `J ∩ U ⊆ (s, d]` with `d ∈ J`, every time of
which is a left-accumulation time of the window. -/
theorem exists_window_of_ordConnected {J : Set ℝ} (hJ : J.OrdConnected) {s t₀ : ℝ} (hs : s ∈ J)
    (ht₀ : t₀ ∈ J) (hst₀ : s < t₀) :
    ∃ d ∈ J, ∃ U : Set ℝ, IsOpen U ∧ t₀ ∈ U ∧ J ∩ U ⊆ Ioc s d ∧
      ∀ t ∈ J ∩ U, MetricFlow.IsLeftAccumulationTime (J ∩ U) t := by
  by_cases h : ∃ d ∈ J, t₀ < d
  · obtain ⟨d, hd, ht₀d⟩ := h
    refine ⟨d, hd, Ioo s d, isOpen_Ioo, ⟨hst₀, ht₀d⟩, fun t ht => ⟨ht.2.1, ht.2.2.le⟩,
      fun t ht => ?_⟩
    exact MetricFlow.isLeftAccumulationTime_of_Ioo_subset ht.2.1 fun r hr =>
      ⟨hJ.out hs ht.1 ⟨hr.1.le, hr.2.le⟩, hr.1, hr.2.trans ht.2.2⟩
  · simp only [not_exists, not_and, not_lt] at h
    refine ⟨t₀, ht₀, Ioi s, isOpen_Ioi, hst₀, fun t ht => ⟨ht.2, h t ht.1⟩, fun t ht => ?_⟩
    exact MetricFlow.isLeftAccumulationTime_of_Ioo_subset ht.2 fun r hr =>
      ⟨hJ.out hs ht.1 ⟨hr.1.le, hr.2.le⟩, hr.1⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {J : Set ℝ}
  (hJ : J.OrdConnected)
  (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d, MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
  (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K)
  (hsrf : IsSuperRicciFlowOn g (interior J))

attribute [local instance] borelOf

/-- The evolving metric flow over `J`, in this file. -/
local notation "𝓕" => evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf

/-- The identification of space-time over `J` with `M × J`: `(t, x) ↦ (x, t)`. -/
def evolvingIntervalSpaceTimeToProd (p : (𝓕).SpaceTime) : M × J :=
  (p.point, p.time)

/-- The identification of `M × J` with space-time over `J`: `(x, t) ↦ (t, x)`. -/
def evolvingIntervalProdToSpaceTime (q : M × J) : (𝓕).SpaceTime :=
  ⟨q.2, q.1⟩

/-- The space-time points with times in an open set `U` form an open set in the natural
topology. -/
private theorem isOpen_setOf_time_mem_inter {U : Set ℝ} (hU : IsOpen U) :
    IsOpen {p : (𝓕).SpaceTime | (p.time : ℝ) ∈ J ∩ U} := by
  have h : {p : (𝓕).SpaceTime | (p.time : ℝ) ∈ J ∩ U} = (fun p => (p.time : ℝ)) ⁻¹' U := by
    ext p
    exact ⟨fun hp => hp.2, fun hp => ⟨p.time.2, hp⟩⟩
  rw [h]
  exact hU.preimage (MetricFlow.continuous_time _)

/-- **Natural continuity on a window.** On the space-time points with times in a window
`J ∩ U ⊆ [s, d]` of a compact slab of `J` whose times are left-accumulation times of the window,
the map `(t, x) ↦ (x, t)` is continuous. -/
theorem continuousOn_evolvingIntervalSpaceTimeToProd {s d : ℝ} (hs : s ∈ J) (hd : d ∈ J)
    (hsd : s ≤ d) {U : Set ℝ} (hW : J ∩ U ⊆ Icc s d)
    (hWl : ∀ t ∈ J ∩ U, MetricFlow.IsLeftAccumulationTime (J ∩ U) t) :
    ContinuousOn (evolvingIntervalSpaceTimeToProd hJ hg hK hsrf)
      {p : (𝓕).SpaceTime | (p.time : ℝ) ∈ J ∩ U} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hslab : Continuous fun p : ((𝓕).restrict (inter_subset_left : J ∩ U ⊆ J)).SpaceTime =>
      ((p.point : M), p.time) :=
    continuous_evolvingSpaceTimeToProd (hK s hs d hd hsd) (hab := hsd) (hg := hg s hs d hd hsd)
      (hsrf := isSuperRicciFlowOn_Ioo_of_ordConnected hJ hsrf hs hd) (hJ := hW)
  have hincl : Continuous fun q : M × ↥(J ∩ U) => (q.1, (⟨q.2, q.2.2.1⟩ : J)) :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  exact (hincl.comp (hslab.comp ((𝓕).continuous_restrictSpaceTimeEquiv_symm
    inter_subset_left fun t => hWl t t.2))).congr fun _ => rfl

/-- **Natural continuity of the inverse on a window.** On the points of `M × J` with times in a
window `J ∩ U ⊆ [s, d]` of a compact slab of `J` whose times are left-accumulation times of the
window, the map `(x, t) ↦ (t, x)` to space-time with its natural topology is continuous. -/
theorem continuousOn_evolvingIntervalProdToSpaceTime {s d : ℝ} (hs : s ∈ J) (hd : d ∈ J)
    (hsd : s ≤ d) {U : Set ℝ} (hW : J ∩ U ⊆ Icc s d)
    (hWl : ∀ t ∈ J ∩ U, MetricFlow.IsLeftAccumulationTime (J ∩ U) t) :
    ContinuousOn (evolvingIntervalProdToSpaceTime hJ hg hK hsrf)
      {q : M × J | (q.2 : ℝ) ∈ J ∩ U} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hslab : Continuous fun q : M × ↥(J ∩ U) =>
      (⟨q.2, q.1⟩ : ((𝓕).restrict (inter_subset_left : J ∩ U ⊆ J)).SpaceTime) :=
    continuous_evolvingProdToSpaceTime (hK s hs d hd hsd) (hab := hsd)
      (hg := hg s hs d hd hsd) (hsrf := isSuperRicciFlowOn_Ioo_of_ordConnected hJ hsrf hs hd)
      (hJ := hW) hWl
  have hmap : Continuous fun q : {q : M × J | (q.2 : ℝ) ∈ J ∩ U} =>
      ((q.1.1, ⟨q.1.2, q.2⟩) : M × ↥(J ∩ U)) :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  exact (continuous_subtype_val.comp (((𝓕).continuous_restrictSpaceTimeEquiv
    inter_subset_left).comp (hslab.comp hmap))).congr fun _ => rfl

/-- **Natural-topology continuity of the identification with `M × J`.** For every
order-connected `J`, the map `(t, x) ↦ (x, t)` from space-time over `J` with its natural
topology to `M × J` with the product topology is continuous. -/
theorem continuous_evolvingIntervalSpaceTimeToProd :
    Continuous (evolvingIntervalSpaceTimeToProd hJ hg hK hsrf) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hp : MetricFlow.IsLeftAccumulationTime J p.time
  · obtain ⟨s, hs, -, hst⟩ := hp 1 one_pos
    obtain ⟨d, hd, U, hU, hpU, hW, hWl⟩ := exists_window_of_ordConnected hJ hs p.time.2 hst
    have hpW := hW ⟨p.time.2, hpU⟩
    exact (continuousOn_evolvingIntervalSpaceTimeToProd hJ hg hK hsrf hs hd
      (hpW.1.le.trans hpW.2) (hW.trans Ioc_subset_Icc_self) hWl).continuousAt
      ((isOpen_setOf_time_mem_inter hJ hg hK hsrf hU).mem_nhds ⟨p.time.2, hpU⟩)
  · have hn := (isOpen_singleton_iff_nhds_eq_pure p).mp
      (MetricFlow.isOpen_singleton_of_not_leftAccumulation (𝓕) p hp)
    rw [ContinuousAt, hn]
    exact tendsto_pure_nhds _ _

/-- **Continuity of the inverse identification at left-accumulation times.** If every time of
the order-connected `J` is a left-accumulation time of `J`, the map `(x, t) ↦ (t, x)` from
`M × J` with the product topology to space-time over `J` with its natural topology is
continuous. -/
theorem continuous_evolvingIntervalProdToSpaceTime
    (hJl : ∀ t ∈ J, MetricFlow.IsLeftAccumulationTime J t) :
    Continuous (evolvingIntervalProdToSpaceTime hJ hg hK hsrf) := by
  refine continuous_iff_continuousAt.mpr fun q => ?_
  obtain ⟨s, hs, -, hst⟩ := hJl q.2 q.2.2 1 one_pos
  obtain ⟨d, hd, U, hU, hqU, hW, hWl⟩ := exists_window_of_ordConnected hJ hs q.2.2 hst
  have hqW := hW ⟨q.2.2, hqU⟩
  have hT : IsOpen {q : M × J | (q.2 : ℝ) ∈ J ∩ U} := by
    have h : {q : M × J | (q.2 : ℝ) ∈ J ∩ U} = (fun q : M × J => (q.2 : ℝ)) ⁻¹' U := by
      ext q
      exact ⟨fun hq => hq.2, fun hq => ⟨q.2.2, hq⟩⟩
    rw [h]
    exact hU.preimage (continuous_subtype_val.comp continuous_snd)
  exact (continuousOn_evolvingIntervalProdToSpaceTime hJ hg hK hsrf hs hd
    (hqW.1.le.trans hqW.2) (hW.trans Ioc_subset_Icc_self) hWl).continuousAt
    (hT.mem_nhds ⟨q.2.2, hqU⟩)

/-- **Journal Theorem 3.36, last assertion, evolving case, over an arbitrary interval of
times.** Let `g_t` be smooth on every compact slab of the order-connected set `J`, with
`∂ₜg ≥ -2 Ric` at interior times, and let `K` satisfy the evolving heat-kernel contract on every
compact slab of `J`. If every time of `J` is a left-accumulation time of `J` (for an interval:
`J` has no least element, e.g. `(a, b]` with `g` not extending to `a`, or `(-∞, 0]`), then the
natural topology of the evolving metric flow over `J` agrees with the product topology on
`M × J`: `(t, x) ↦ (x, t)` is a homeomorphism. -/
def evolvingIntervalSpaceTimeHomeomorph
    (hJl : ∀ t ∈ J, MetricFlow.IsLeftAccumulationTime J t) : (𝓕).SpaceTime ≃ₜ M × J where
  toFun := evolvingIntervalSpaceTimeToProd hJ hg hK hsrf
  invFun := evolvingIntervalProdToSpaceTime hJ hg hK hsrf
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_evolvingIntervalSpaceTimeToProd hJ hg hK hsrf
  continuous_invFun := continuous_evolvingIntervalProdToSpaceTime hJ hg hK hsrf hJl

/-- The homeomorphism sends `(t, x)` to `(x, t)`. -/
@[simp] theorem evolvingIntervalSpaceTimeHomeomorph_apply
    (hJl : ∀ t ∈ J, MetricFlow.IsLeftAccumulationTime J t) (p : (𝓕).SpaceTime) :
    evolvingIntervalSpaceTimeHomeomorph hJ hg hK hsrf hJl p = (p.point, p.time) :=
  rfl

/-- **Journal Theorem 3.36, last assertion, evolving case, over an interval without least
element.** The hypothesis of `evolvingIntervalSpaceTimeHomeomorph` for an order-connected `J`:
every time of `J` has an earlier time in `J`. -/
def evolvingIntervalSpaceTimeHomeomorphOfExistsLT (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t) :
    (𝓕).SpaceTime ≃ₜ M × J :=
  evolvingIntervalSpaceTimeHomeomorph hJ hg hK hsrf fun t ht =>
    let ⟨_, hs, hst⟩ := hJl t ht
    MetricFlow.isLeftAccumulationTime_of_Ioo_subset hst fun _ hr =>
      hJ.out hs ht ⟨hr.1.le, hr.2.le⟩

end Bamler.SmoothFlow

end
