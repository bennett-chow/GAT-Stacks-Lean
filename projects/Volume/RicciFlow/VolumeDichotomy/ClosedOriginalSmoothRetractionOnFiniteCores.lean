/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalRetractionInAdaptedGauges
import RicciFlow.VolumeDichotomy.ClosedOriginalInverseChartCollisions
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict

/-! # One inverse map on the union of the actual finite physical cores -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- Coordinate description of the same retraction that is inverted on a finite physical
core. The limiting inverse chart has the prescribed ambient position at every point. -/
def HasPhysicalRetractionGauge
    {d n : ℕ} {M V N X : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin n)) V]
    (e : V → X) (b : M → X) (π : ℕ → N → V) (a : ℕ → M → N) (p : M) : Prop :=
  let c := extChartAtPartialDiffeomorph (𝓡 d) ∞ p
  ∃ (D : PartialDiffeomorph (𝓡 n) (𝓡 d) V (EuclideanSpace ℝ (Fin d)) ∞)
      (B : Set (EuclideanSpace ℝ (Fin d))) (o : ℕ),
    IsOpen B ∧ c p ∈ B ∧ B ⊆ c.target ∧ B ⊆ D.target ∧
    (∀ z ∈ B, e (D.symm z) = b (c.symm z)) ∧
    (∀ i z, z ∈ B → π (i+o) (a (i+o) (c.symm z)) ∈ D.source) ∧
    (∀ i, ContDiffOn ℝ ∞ (fun z => D (π (i+o) (a (i+o) (c.symm z)))) B) ∧
    MapCInfConvergenceOnCompacts B (fun i z => D (π (i+o) (a (i+o) (c.symm z)))) id

end RicciFlow.VolumeDichotomy

namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Metric jets of the actual finite physical charts and adapted gauges of the common
retraction are realized on the same rows for which the entire union is embedded. -/
theorem original_smooth_retraction_on_finite_cores (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : (P.originalOpenPairs none).times) {J : Type*} [Finite J] (idx : J → ι)
    (ht : ∀ j, t.val ∈ interior (K (idx j)).lim.times) (p : ∀ j, (K (idx j)).lim.Carrier)
    (C : ∀ j, Set (K (idx j)).lim.Carrier) (cC : ∀ j, IsCompact (C j))
    (occupied : ∃ j, (C j).Nonempty) :
    let n := Module.finrank ℝ E
    let V := P.originalAtlasSliceDomain σ K t n
    let e (x : V) := SliceManifold.toSlice (F := (P.originalOpenPairs none).flow) t.2 x.val
    ∀ [SigmaCompactSpace V], ∃ (o : ℕ) (a : ∀ j, ℕ → (K (idx j)).lim.Carrier → N)
      (π : ℕ → N → V), (∀ j i, ∃ hi : t.val ∈ ((K (idx j)).chart (i+o)).times, ∀ x,
        a j i x = (((K (idx j)).chart (i+o)).slice ⟨t,hi⟩ ((K (idx j)).toCarrier (i+o) x)).val) ∧
      ∃ da : ∀ j i, IsLocalDiffeomorph (𝓡 (K (idx j)).lim.dim) 𝓘(ℝ, E) ∞ (a j i),
      (∀ j, MetricCInfConvergenceOnCompacts (fun i => localPullMetric
        (P.metric (σ (i+o)) t) (a j i) (da j i)) ((K (idx j)).lim.metric t)
        ((K (idx j)).lim.metric t)) ∧
      (∀ j x, x ∈ C j → HasPhysicalRetractionGauge (d := (K (idx j)).lim.dim) (n := n) e
        ((K (idx j)).lim.slice ⟨t,interior_subset (ht j)⟩) π (a j) x) ∧
      (∀ j, TendstoUniformlyOn (fun i x => e (π i (a j i x)))
        ((K (idx j)).lim.slice ⟨t,interior_subset (ht j)⟩) atTop (C j)) ∧
      ∀ᶠ i in atTop, let D := ⋃ j, a j i '' C j
        InjOn (π i) D ∧ IsLocalDiffeomorphOn 𝓘(ℝ, E) (𝓡 n) ∞ (π i) D := by
  classical
  intro n V e _
  choose b db _ _ iden using fun j => P.original_whole_chart_in_native_slice σ K t
    (idx j) (ht j) (p j)
  let core := ⋃ j, b j '' C j
  have compact : IsCompact core :=
    isCompact_iUnion fun j => (cC j).image (db j).contMDiff.continuous
  obtain ⟨j,z,hz⟩ := occupied
  have ne : core.Nonempty := ⟨b j z,mem_iUnion.mpr ⟨j,z,hz,rfl⟩⟩
  obtain ⟨W,inc,o₁,rec⟩ := P.original_retracted_jets_on_prescribed_charts
    full conc σ hσ K t core compact ne
  obtain ⟨o₂,map⟩ := P.original_whole_metric_on_finite_charts σ (fun j => K (idx j))
  let o := max o₁ o₂
  let θ := fun i : ℕ => i+o
  have mono : StrictMono θ := strictMono_id.add_const o
  obtain ⟨π,test⟩ := rec θ mono (fun i => (le_max_left _ _).trans (Nat.le_add_left o i))
  choose g dg _ ag met using fun j => map θ mono
    (fun i => (le_max_right _ _).trans (Nat.le_add_left o i)) j t (interior_subset (ht j)) (p j)
  let htime j i := (ag j i).choose
  let a (j : J) (i : ℕ) (x : (K (idx j)).lim.Carrier) : N :=
    (((K (idx j)).chart (i+o)).slice ⟨t,htime j i⟩ ((K (idx j)).toCarrier (i+o) x)).val
  have da j i : IsLocalDiffeomorph (𝓡 (K (idx j)).lim.dim) 𝓘(ℝ, E) ∞ (a j i) :=
    (show g j i = a j i from funext (ag j i).choose_spec) ▸ dg j i
  have physical j i : ∃ hi : t.val ∈ ((K (idx j)).chart (i+o)).times, ∀ x,
      a j i x = (((K (idx j)).chart (i+o)).slice ⟨t,hi⟩ ((K (idx j)).toCarrier (i+o) x)).val :=
    ⟨htime j i,fun _ => rfl⟩
  let B j := (K (idx j)).lim.slice ⟨t,interior_subset (ht j)⟩
  have inside j x (hx : x ∈ C j) : B j x ∈ e '' (W : Set V) :=
    ⟨b j x,inc (mem_iUnion.mpr ⟨j,x,hx,rfl⟩),iden j x⟩
  have facts j x (hx : x ∈ C j) := test (idx j) (ht j) (a j) (.of_forall (physical j))
    (fun i => (da j i).contMDiff) x (inside j x hx)
  let F i := e ∘ π i
  have emb : Injective e := (SliceManifold.injective_toSlice t.2).comp Subtype.val_injective
  have joint (j : J) (x : (K (idx j)).lim.Carrier) (hx : x ∈ C j) :
      Tendsto (fun y : ℕ × (K (idx j)).lim.Carrier => F y.1 (a j y.1 y.2))
        (atTop ×ˢ 𝓝 x) (𝓝 (B j x)) := by
    let : SecondCountableTopology (K (idx j)).lim.Carrier :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (K (idx j)).lim.dim)) _
    apply tendsto_of_subseq_tendsto
    intro y hy
    obtain ⟨l,hl,hi⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_fst.comp hy)
    exact ⟨l,(facts j x hx).2.2 _ hi _ ((tendsto_snd.comp hy).comp hl.tendsto_atTop)⟩
  have sep (j k : J) : ∀ᶠ i in atTop, ∀ x ∈ C j, ∀ y ∈ C k,
      F i (a j i x) = F i (a k i y) → a j i x = a k i y := by
    apply P.original_injectivity_between_prescribed_cores σ (K (idx j)) (K (idx k)) t
      (interior_subset (ht j)) (interior_subset (ht k)) o (htime j) (htime k) F (B j) (B k)
      (C j) (C k) (cC j) (cC k)
    · exact joint j
    · exact joint k
    · intro x hx
      obtain ⟨U,op,hp,late⟩ := (facts j x hx).2.1
      exact ⟨U,op.mem_nhds hp,late.mono fun i hi y hy z hz eq => hi.2 hy hz (emb eq)⟩
    · intro x _ y _ eq
      exact congrArg (fun v : (P.originalOpenPairs none).flow.Slice t =>
        (⟨t,v⟩ : (P.originalOpenPairs none).flow.SpaceTime)) eq
  have diffeo (j : J) : ∀ᶠ i in atTop, ∀ x ∈ C j,
      IsLocalDiffeomorphAt 𝓘(ℝ, E) (𝓡 n) ∞ (π i) (a j i x) := by
    choose U op mem late using fun x : C j => (facts j x x.2).2.1
    obtain ⟨S,cover⟩ := (cC j).elim_nhds_subcover' (fun x hx => U ⟨x,hx⟩)
      (fun x hx => (op ⟨x,hx⟩).mem_nhds (mem ⟨x,hx⟩))
    filter_upwards [eventually_all.mpr (fun s : S => late s.val)] with i hi x hx
    obtain ⟨z,hz,hit⟩ := mem_iUnion₂.mp (cover hx)
    exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp
      ((hi ⟨z,hz⟩).1 ⟨x,hit⟩) (da j i x)
  refine ⟨o,a,π,physical,da,?_,?_,?_,?_⟩
  · intro j
    have eq : g j = a j := funext fun i => funext (ag j i).choose_spec
    simpa only [eq] using met j
  · intro j x hx
    obtain ⟨D,S,off,op,inside,source,tgt,read,land,smooth,jets⟩ := (facts j x hx).1
    exact ⟨D,S,off,op,inside,source,tgt,fun z hz => (read z hz).2,land,smooth,jets⟩
  · intro j
    let : SecondCountableTopology (K (idx j)).lim.Carrier :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (K (idx j)).lim.dim)) _
    apply closedChart_uniform_on_compact_of_moving_observations (C j) (cC j) _ (B j)
      ((K (idx j)).lim.continuous_slice _).continuousOn
    exact fun x hx k hk y _ hy => (facts j x hx).2.2 k hk y hy
  · filter_upwards [closedRegularSlice_injective_on_finite_core_union a F C sep,
      eventually_all.mpr diffeo] with i hi hd
    refine ⟨fun _ hx _ hy eq => hi hx hy (congrArg e eq),?_⟩
    rintro ⟨_,hx⟩
    obtain ⟨j,x,onCore,rfl⟩ := mem_iUnion.mp hx
    exact hd j x onCore

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
