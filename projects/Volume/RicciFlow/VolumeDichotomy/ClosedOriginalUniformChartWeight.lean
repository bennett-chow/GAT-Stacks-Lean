/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalChartSeedNeighborhood
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientCompactMassUnion
import RicciFlow.VolumeDichotomy.ClosedRegularTransportedChartTests

/-! # Uniform control of actual transferred weights on compact seed supports -/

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

/-- On a compact core of the first chart, a continuous compact test transported
from the second chart converges uniformly across the entire physical overlap.
The two maps agree eventually with the prescribed original row maps. -/
theorem original_uniform_chart_weight_on_compact_core (full : Q.times = Iic h)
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
    (w : B.lim.Carrier → ℝ) (cw : Continuous w) (compact : HasCompactSupport w)
    (v : A.lim.Carrier → ℝ) (cv : Continuous v)
    (C : Set A.lim.Carrier) (cC : IsCompact C)
    (identify : ∀ x ∈ C, v x = (B.lim.slice ⟨t, interior_subset hb⟩).extend w 0
      (A.lim.slice ⟨t, interior_subset ha⟩ x)) (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ C, |(b i).extend w 0 (a i x) - v x| < ε := by
  classical
  let A₀ := A.lim.slice ⟨t, interior_subset ha⟩
  let B₀ := B.lim.slice ⟨t, interior_subset hb⟩
  have overlap x (hx : x ∈ C) y (eq : A.lim.toSpaceTime (x, ⟨t, interior_subset ha⟩) =
      B.lim.toSpaceTime (y, ⟨t, interior_subset hb⟩)) : v x = w y := by
    have xy : A₀ x = B₀ y := by
      simpa only [RegularChart.toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq, true_and] using eq
    have hval : v x = B₀.extend w 0 (A₀ x) := identify x hx
    rw [xy,(B.lim.injective_slice _).extend_apply] at hval
    exact hval
  have covered x (hx : x ∈ C) (nz : v x ≠ 0) :
      ∃ y, A.lim.toSpaceTime (x, ⟨t, interior_subset ha⟩) =
        B.lim.toSpaceTime (y, ⟨t, interior_subset hb⟩) := by
    have hit : A₀ x ∈ range B₀ := by
      by_contra out
      exact nz ((identify x hx).trans (extend_apply' w (fun _ => (0 : ℝ)) _ out))
    obtain ⟨y,hy⟩ := hit
    exact ⟨y,by simpa only [RegularChart.toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq, true_and]
      using hy.symm⟩
  have near := closedRegularSlice_zero_extended_chart_test_tendsto
    ((P.original_strict_past_setting full conc).comp_strictMono hσ) A B ha hb cC v w cv cw
    compact overlap covered ε pos
  filter_upwards [hθ.tendsto_atTop.eventually near,
    hθ.tendsto_atTop.eventually B.eventually_embedding,arow,brow] with i hi emb ar br
  obtain ⟨ia,ib,small⟩ := hi
  obtain ⟨_,ma⟩ := ar
  obtain ⟨_,mb⟩ := br
  let S x := (A.chart (θ i)).toSpaceTime (A.toCarrier (θ i) x, ⟨t, ia⟩)
  let T y := (B.chart (θ i)).toSpaceTime (B.toCarrier (θ i) y, ⟨t, ib⟩)
  have eq (x : A.lim.Carrier) (y : B.lim.Carrier) : S x = T y ↔ a i x = b i y := by
    simp only [S,T,RegularChart.toSpaceTime,SpaceTime.mk.injEq,heq_eq_eq,true_and,ma,mb]
    exact Subtype.ext_iff
  have it : Injective T := fun _ _ hit => emb.2.1
    (congrArg Prod.fst ((B.chart (θ i)).isOpenEmbedding_toSpaceTime.injective hit))
  have inj : Injective (b i) := by
    intro x y eqn
    apply emb.2.1
    apply (B.chart (θ i)).injective_slice ⟨t,ib⟩
    exact Subtype.ext ((mb x).symm.trans (eqn.trans (mb y)))
  intro x hx
  have same : (b i).extend w 0 (a i x) = T.extend w 0 (S x) := by
    by_cases hit : a i x ∈ range (b i)
    · obtain ⟨y,hy⟩ := hit
      rw [(eq x y).mpr hy.symm,← hy,inj.extend_apply,it.extend_apply]
    · have miss : S x ∉ range T := fun ⟨y,hy⟩ => hit ⟨y,((eq x y).mp hy.symm).symm⟩
      simp only [extend_apply' _ _ _ hit,extend_apply' _ _ _ miss,Pi.zero_apply]
  rw [same,← Real.dist_eq,dist_comm]
  exact small x hx

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
