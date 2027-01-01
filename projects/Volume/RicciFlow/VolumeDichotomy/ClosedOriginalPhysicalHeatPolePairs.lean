/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalTimewiseDistances
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryActualCompactPoles

/-! # Two actual physical representatives at the good later times -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow DifferentialGeometry
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A regular chart point has a convergent representative whose value at every
admitted row is exactly the stated physical chart point. -/
theorem original_chart_point_has_prescribed_representatives (full : Q.times = Iic h) (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (t : K.lim.times) (p : K.lim.Carrier) :
    let x := K.lim.toSpaceTime (p, t)
    ∃ xs : ∀ i, (P.originalOpenPairs (some (σ i))).flow.SpaceTime,
      let X := extend (P := fun o => P.originalOpenPairs (o.map σ)) x xs
      (P.originalOpenComparison.reindex (Option.map σ)).PointConvergesWithin
        (fun o => (X o).time) (fun o => (X o).point) ∅ ∧
      ∀ (i : ℕ) (hi : t.val ∈ (K.chart i).times),
        xs i = (K.chart i).toSpaceTime (K.toCarrier i p, ⟨t, hi⟩) := by
  classical
  intro x
  let anchor (i : ℕ) : (P.originalOpenPairs (some (σ i))).flow.SpaceTime := by
    let times := (P.originalOpenPairs_nontrivial full (some (σ i))).nonempty
    let s := Classical.choose times
    have hs := Classical.choose_spec times
    exact ⟨⟨s, hs⟩, Classical.choice ((P.originalOpenPairs (some (σ i))).nonempty_slice ⟨s, hs⟩)⟩
  let xs (i : ℕ) : (P.originalOpenPairs (some (σ i))).flow.SpaceTime :=
    if ht : (t : ℝ) ∈ (K.chart i).times then
      (K.chart i).toSpaceTime (K.toCarrier i p, ⟨t, ht⟩) else anchor i
  let X := extend (P := fun o => P.originalOpenPairs (o.map σ)) x xs
  have chart : ConvergesIff (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅ K.lim K.chart K.toCarrier :=
    ConvergesIff.reindex_congr (show (Option.map σ ∘ Option.map id) = Option.map σ from by
      funext o; cases o <;> rfl) HEq.rfl HEq.rfl HEq.rfl (K.converges_iff id strictMono_id)
  have hx : (P.originalOpenComparison.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) ∅ := by
    apply (chart p t xs).mpr
    refine ⟨fun _ => (p, (t : ℝ)), ?_, tendsto_const_nhds⟩
    filter_upwards [K.eventually_embedding] with i hi
    have ht := hi.1 t.2
    refine ⟨ht, t.2, ?_⟩
    dsimp only [xs]
    rw [dite_eq_left ht]
  exact ⟨xs,hx,fun i hi => dite_eq_left hi⟩

/-- Choose the extraction before the later times or poles. At each good time,
the two chart representatives converge on the original comparison, have that
same physical time eventually, and realize every strict upper bound on their
limiting distance. The first pole also belongs to a fixed terminal parabolic
ball on all sufficiently late original rows. -/
theorem exists_original_rows_for_actual_heat_pole_pairs (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (terminal : Q.HasSingletonSlice h) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    let R := fun o => P.originalOpenPairs (o.map σ)
    let C := P.originalOpenComparison.reindex (Option.map σ)
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ (s T : ℝ), s < T → T < h → ∃ t : ℕ → ℝ,
      (∀ n, t n ∈ Ioo s T) ∧ Tendsto t atTop (𝓝 s) ∧
      ∀ n (A B : ConvergenceChart R C ∅) (ha : t n ∈ A.lim.times) (hb : t n ∈ B.lim.times)
        (p : A.lim.Carrier) (q : B.lim.Carrier),
        let x := A.lim.toSpaceTime (p, ⟨t n, ha⟩)
        let y := B.lim.toSpaceTime (q, ⟨t n, hb⟩)
        ∃ (xs ys : ∀ i, (R (some i)).flow.SpaceTime) (D : ℝ≥0), 1 ≤ D ∧
          C.PointConvergesWithin
            (fun o => (extend x xs o).time) (fun o => (extend x xs o).point) ∅ ∧
          C.PointConvergesWithin
            (fun o => (extend y ys o).time) (fun o => (extend y ys o).point) ∅ ∧
          ∀ r : ℝ≥0, dist x.point y.point < r → ∀ᶠ i in atTop,
            let k := σ (κ i)
            let a := P.originalOpenPoint (some k) (xs (κ i))
            let b := P.originalOpenPoint (some k) (ys (κ i))
            (a.time : ℝ) = t n ∧ (b.time : ℝ) = t n ∧
            (∃ hp : h - (D ^ 2 : ℝ≥0) ∈ (P.poleRows (some k)).times,
              a ∈ (P.poleRows (some k)).flow.parabolicBall (P.terminalRow k) D hp) ∧
            riemannianEDistOf (P.metric k a.time) a.point.val b.point.val ≤ r := by
  intro R C
  obtain ⟨κ,hκ,times⟩ := P.exists_original_rows_for_distances_at_later_times full conc σ hσ
  refine ⟨κ,hκ,?_⟩
  intro s T hs ht
  obtain ⟨t,between,limit,rows⟩ := times s T hs ht
  refine ⟨t,between,limit,?_⟩
  intro n A B ha hb p q x y
  obtain ⟨xs,hx,mx⟩ := P.original_chart_point_has_prescribed_representatives
    full σ A ⟨t n,ha⟩ p
  obtain ⟨ys,hy,my⟩ := P.original_chart_point_has_prescribed_representatives
    full σ B ⟨t n,hb⟩ q
  obtain ⟨D,hD,ball⟩ := P.eventually_original_chart_compact_poles_in_terminal_ball
    full conc terminal σ hσ A ⟨t n,ha⟩ {p} isCompact_singleton
  refine ⟨xs,ys,D,hD,hx,hy,?_⟩
  intro r hr
  let d := dist x.point y.point
  have gap : 0 < (r : ℝ) - d := sub_pos.mpr hr
  have ds := rows n A B ha hb {p} {q} isCompact_singleton isCompact_singleton ((r : ℝ)-d) gap
  filter_upwards [ds,hκ.tendsto_atTop.eventually ball] with i data inside
  obtain ⟨ta,tb,compare⟩ := data
  obtain ⟨hp,_,pole⟩ := inside
  have timeA := mx (κ i) ta
  have timeB := my (κ i) tb
  rw [timeA,timeB]
  refine ⟨rfl,rfl,⟨hp,pole p rfl⟩,?_⟩
  let v := (A.chart (κ i)).slice ⟨t n,ta⟩ (A.toCarrier (κ i) p)
  let w := (B.chart (κ i)).slice ⟨t n,tb⟩ (B.toCarrier (κ i) q)
  change edist v w ≤ (r : ℝ≥0∞)
  have near : |dist v w - d| < (r : ℝ) - d := compare p rfl q rfl
  have le : dist v w ≤ r := by linarith [(abs_lt.mp near).2]
  simpa only [edist_dist,ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal le

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
