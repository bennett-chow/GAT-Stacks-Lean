/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientCompactMassUnion

/-! # Physical chart tests away from their limiting support -/

noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- If the point of the first chart lies outside the compact support in the second
chart, the physical zero extensions vanish identically on one fixed neighborhood
of that point on every sufficiently late row. This includes points on the boundary
of the second chart image. Both maps use the prescribed original physical rows. -/
theorem original_chart_seed_zero_near_point_off_limiting_support (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ θ : ℕ → ℕ) (hσ : StrictMono σ) (hθ : StrictMono θ)
    (A B : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : ℝ) (ha : t ∈ interior A.lim.times) (hb : t ∈ interior B.lim.times)
    (a : ℕ → A.lim.Carrier → N) (b : ℕ → B.lim.Carrier → N)
    (arow : ∀ᶠ i in atTop, ∃ hi : t ∈ (A.chart (θ i)).times, ∀ x,
      a i x = ((A.chart (θ i)).slice ⟨t, hi⟩ (A.toCarrier (θ i) x)).val)
    (brow : ∀ᶠ i in atTop, ∃ hi : t ∈ (B.chart (θ i)).times, ∀ x,
      b i x = ((B.chart (θ i)).slice ⟨t, hi⟩ (B.toCarrier (θ i) x)).val)
    (f : B.lim.Carrier → ℝ) (compact : HasCompactSupport f) (p : A.lim.Carrier)
    (miss : A.lim.slice ⟨t, interior_subset ha⟩ p ∉
      B.lim.slice ⟨t, interior_subset hb⟩ '' tsupport f) :
    ∃ U : Set A.lim.Carrier, IsOpen U ∧ p ∈ U ∧
      ∀ᶠ i in atTop, EqOn ((b i).extend f 0 ∘ a i) 0 U := by
  classical
  let T := B.lim.slice ⟨t, interior_subset hb⟩ '' tsupport f
  have closed : IsClosed T := (compact.image (B.lim.continuous_slice _)).isClosed
  let v := A.lim.slice ⟨t, interior_subset ha⟩
  have op : IsOpen (v ⁻¹' Tᶜ) := closed.isOpen_compl.preimage (A.lim.continuous_slice _)
  let : LocallyCompactSpace A.lim.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin A.lim.dim)) _
  obtain ⟨K,cK,hp,hK⟩ := exists_compact_between (isCompact_singleton (x := p)) op
    (singleton_subset_iff.mpr miss)
  have dis : Disjoint ((fun z => A.lim.toSpaceTime (z,⟨t, interior_subset ha⟩)) '' K)
      ((fun y => B.lim.toSpaceTime (y,⟨t, interior_subset hb⟩)) '' tsupport f) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨y,hy,same⟩
    apply hK hz
    refine ⟨y,hy,?_⟩
    simpa only [RegularChart.toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq, true_and] using same
  have sep := A.eventually_disjoint_sliceImages_of_isCompact
    ((P.original_strict_past_setting full conc).comp_strictMono hσ) B ha hb cK compact dis
  refine ⟨interior K,isOpen_interior,singleton_subset_iff.mp hp,?_⟩
  filter_upwards [hθ.tendsto_atTop.eventually sep,arow,brow,
    hθ.tendsto_atTop.eventually B.eventually_embedding] with i hi hai hbi emb
  obtain ⟨_,_,separate⟩ := hi
  obtain ⟨_,ma⟩ := hai
  obtain ⟨_,mb⟩ := hbi
  have inj : Injective (b i) := by
    intro y z eq
    apply emb.2.1
    apply (B.chart (θ i)).injective_slice _
    exact Subtype.ext ((mb y).symm.trans (eq.trans (mb z)))
  intro z hz
  change (b i).extend f 0 (a i z) = 0
  by_cases hit : a i z ∈ range (b i)
  · obtain ⟨y,hy⟩ := hit
    rw [← hy,inj.extend_apply]
    by_contra nz
    apply Set.disjoint_left.mp separate ⟨z,interior_subset hz,rfl⟩
    refine ⟨y,subset_tsupport f nz,?_⟩
    simp only [RegularChart.toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq, true_and]
    exact Subtype.ext ((mb y).symm.trans (hy.trans (ma z)))
  · exact extend_apply' f (0 : N → ℝ) (a i z) hit

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
