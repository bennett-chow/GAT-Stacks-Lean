/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box216BridgeStarPrime
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction

/-! # ConeALE box #1, child (v): transport of `ℛ*_X` through the bridge isometry

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the identification of `R_{<0}` with
`L.limit` (l.7393 ff., Lemma 19.1), used implicitly at l.7562–7566 (proof of Theorem 2.16).

* `box216BridgeTransport`: the frozen child `Box216BridgeTransportStatement`
  (`Box216BridgeStarPrime.lean`), with no children. For `T_∞ = ∞` the times of `L.limit` are
  `(-∞, 0)`, which are also the times of `R_{<0}`. The static model of `R_{<0}` composed with the
  inverse slice maps of the bridge isometry is a static model of `L.flow`. Regular points
  correspond under the flow isometry (`FlowIsometry.isRegularPoint_iff`) and under the two open
  time restrictions to `(-∞, 0)` (`isRegularPoint_restrict_iff`), which gives `regular_iff`. A
  regular chart of `L.flow`, pulled back by the isometry and lifted through the time restriction
  (`RegularChart.mapFlowIsometry`, `liftTimeRestrictionOfLeftAccumulation`), is a regular chart of
  `R.flow` with the same carrier, times and metric, so its `X`-positions are constant in time
  (`Box216RowStar.worldline`); this gives `worldline`. The local isometry property of the chart
  together with `edist_eq` gives `regular_metric`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair DifferentialGeometry
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

namespace Box216Transport

/-! ## Open time restrictions to `(-∞, 0)` -/

/-- The negative times form an open subset of any time set. -/
theorem isOpen_preimage_of_eq_Iio {I : Set ℝ} {J : Set ℝ} (hJ : J = Iio 0) :
    IsOpen (Subtype.val ⁻¹' J : Set I) := by
  subst hJ
  exact isOpen_Iio.preimage continuous_subtype_val

/-- Every negative time is a left accumulation time of `(-∞, 0)`. -/
theorem isLeftAccumulationTime_of_eq_Iio {J : Set ℝ} (hJ : J = Iio 0) (t : J) :
    IsLeftAccumulationTime J t := by
  subst hJ
  intro ε hε
  have ht : (t : ℝ) < 0 := t.2
  exact ⟨(t : ℝ) - ε / 2, show (t : ℝ) - ε / 2 < 0 by linarith, by linarith, by linarith⟩

/-- Regularity is unchanged by the restriction to the negative times. -/
theorem isRegularPoint_restrict_iff_of_eq_Iio {I J : Set ℝ} {F : MetricFlow.{0} I}
    (hJI : J ⊆ I) (hJ : J = Iio 0) (x : (F.restrict hJI).SpaceTime) :
    (F.restrict hJI).IsRegularPoint x ↔
      F.IsRegularPoint (F.restrictSpaceTimeEquiv hJI x).val :=
  isRegularPoint_restrict_iff hJI (hJ ▸ ordConnected_Iio) (isOpen_preimage_of_eq_Iio hJ)
    (isLeftAccumulationTime_of_eq_Iio hJ) x

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {L : NoncollapsedRFLimit n Y₀ τ₀ ⊤}
  {R : MetricFlowPair.{0} (Iic (0 : ℝ))}

/-- For `T_∞ = ∞` the times of `L.limit` are `(-∞, 0)`. -/
theorem times_eq_Iio (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤) : L.limit.times = Iio 0 := by
  rw [L.times_eq]
  ext t
  simp [limitTimes]

/-- The times of `R_{<0}` are `(-∞, 0)`. -/
theorem negTimes_eq_Iio (ι : RowBridgeIdentification L R) :
    (thm1569Neg R).times = Iio 0 := by
  have hsub : Iio (0 : ℝ) ⊆ R.times := (times_eq_Iio L) ▸ ι.subset
  exact inter_eq_left.mpr hsub

/-- The times of `L.limit` are those of `R_{<0}`. -/
theorem times_eq_negTimes (ι : RowBridgeIdentification L R) :
    L.limit.times = (thm1569Neg R).times :=
  (times_eq_Iio L).trans (negTimes_eq_Iio ι).symm

/-- A time of `L.limit` as a time of `R_{<0}`. -/
def negTime (ι : RowBridgeIdentification L R) (t : L.limit.times) : (thm1569Neg R).times :=
  ⟨t, (times_eq_negTimes ι).subset t.2⟩

/-! ## The static model of `L.flow` -/

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The static model of `R_{<0}` composed with the inverse slice maps of the identification. -/
def transportStatic (ι : RowBridgeIdentification L R) (Sm : StaticModel (thm1569Neg R).flow X) :
    StaticModel L.flow X where
  slice t := (ι.iso.slice t).symm.trans (Sm.slice (negTime ι t))
  measure τ hτ := Sm.measure τ (by rw [← times_eq_negTimes ι]; exact hτ)
  map_kernel s t hst x := by
    have hk := ι.iso.symm.map_kernel s t hst x
    have h2 := Sm.map_kernel (negTime ι s) (negTime ι t) hst ((ι.iso.slice t).symm x)
    have hm := Measure.map_map (μ := L.flow.kernel s t hst x)
      (Sm.measurable_slice (negTime ι s)) (ι.iso.symm.measurable_slice s)
    exact hm.symm.trans ((congrArg (Measure.map (Sm.slice (negTime ι s))) hk).trans h2)

theorem transportStatic_slice_apply (ι : RowBridgeIdentification L R)
    (Sm : StaticModel (thm1569Neg R).flow X) (t : L.limit.times) (y : L.flow.Slice t) :
    (transportStatic ι Sm).slice t y = Sm.slice (negTime ι t) ((ι.iso.slice t).symm y) :=
  rfl

/-! ## Regular points -/

/-- **Regular points of `L.flow` are those of `R_{<0}`**, through the identification. -/
theorem isRegularPoint_iff_neg (ι : RowBridgeIdentification L R) (t : L.limit.times)
    (y : L.flow.Slice t) :
    L.flow.IsRegularPoint ⟨t, y⟩ ↔
      (thm1569Neg R).flow.IsRegularPoint ⟨negTime ι t, (ι.iso.slice t).symm y⟩ := by
  set z := (ι.iso.slice t).symm y
  have e : ι.iso.spaceTimeEquiv ⟨t, z⟩ = ⟨t, y⟩ :=
    congrArg (SpaceTime.mk t) ((ι.iso.slice t).apply_symm_apply y)
  have h1 := ι.iso.isRegularPoint_iff ⟨t, z⟩
  rw [e] at h1
  have h2 := isRegularPoint_restrict_iff_of_eq_Iio (F := R.flow) ι.subset (times_eq_Iio L)
    ⟨t, z⟩
  have h3 := isRegularPoint_restrict_iff_of_eq_Iio (F := R.flow)
    (inter_subset_right : Iio 0 ∩ R.times ⊆ R.times) (negTimes_eq_Iio ι) ⟨negTime ι t, z⟩
  exact h1.trans (h2.trans h3.symm)

/-! ## Charts of `L.flow` as charts of `R.flow` -/

/-- A regular chart of `L.flow` as a regular chart of `R.flow`: pulled back by the
identification and lifted through the open time restriction. -/
def liftChart (ι : RowBridgeIdentification L R) (c : L.flow.RegularChart) :
    R.flow.RegularChart :=
  (c.mapFlowIsometry ι.iso.symm).liftTimeRestrictionOfLeftAccumulation
    (isOpen_preimage_of_eq_Iio (times_eq_Iio L)) (isLeftAccumulationTime_of_eq_Iio
      (times_eq_Iio L))

/-- **The `X`-position along a chart of `L.flow` is constant in time.** -/
theorem chart_position_eq (ι : RowBridgeIdentification L R) (S : Box216RowStar n R)
    (c : L.flow.RegularChart) (p : c.Carrier) (s t : c.times) :
    (transportStatic ι S.Sm).slice ⟨s, c.times_subset s.2⟩ (c.slice s p) =
      (transportStatic ι S.Sm).slice ⟨t, c.times_subset t.2⟩ (c.slice t p) := by
  have hs : (s : ℝ) < 0 := (L.limit.subset (c.times_subset s.2)).1
  have ht : (t : ℝ) < 0 := (L.limit.subset (c.times_subset t.2)).1
  exact S.worldline (liftChart ι c) p s t hs ht

end Box216Transport

open Box216Transport

/-- **Child (v) of `box216BridgeStar'_of_children`: transport through the bridge isometry**
(`Box216BridgeTransportStatement`), with no children. -/
theorem box216BridgeTransport : Box216BridgeTransportStatement := by
  intro n _ Y₀ τ₀ L R ι S
  let Sm := transportStatic ι S.Sm
  have hreg : ∀ (t : L.limit.times) (y : L.flow.Slice t),
      (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.slice t y ∈ range S.ι :=
    fun t y => (isRegularPoint_iff_neg ι t y).trans
      (S.regular_iff (negTime ι t) ((ι.iso.slice t).symm y))
  refine ⟨{
    X := S.X, Sm := Sm, R := S.M, g := S.g, ι := S.ι,
    isOpenEmbedding := S.isOpenEmbedding, denseRange := S.denseRange, edist_eq := S.edist_eq,
    regular_iff := hreg, worldline := ?_, regular_metric := ?_ }⟩
  · intro γ x _ hγ s hs
    obtain ⟨c, hnhds, ⟨p, ⟨s', hs'c⟩⟩, hps⟩ := (γ s).2
    have hγs := hγ s hs
    have hs's : s' = s := congrArg (fun z : L.flow.SpaceTime => (z.time : ℝ)) (hps.trans hγs)
    subst hs's
    have hpt : c.slice ⟨s', hs'c⟩ p = (Sm.slice ⟨s', hs⟩).symm x :=
      eq_of_heq (SpaceTime.mk.inj (hps.trans hγs)).2
    have hnhds' : c.times ∈ 𝓝[L.limit.times] s' := by
      rw [hγs] at hnhds
      exact hnhds
    refine ⟨c.toRegularPartChart, ⟨c, rfl⟩, p, ?_⟩
    filter_upwards [c.openTimes_mem_nhdsWithin s' ⟨hs'c, hnhds'⟩] with r hr
    refine ⟨hr, Subtype.ext ?_⟩
    have hrL : r ∈ L.limit.times := c.times_subset hr.1
    rw [hγ r hrL]
    have hx : Sm.slice ⟨r, hrL⟩ (c.slice ⟨r, hr.1⟩ p) = x := by
      refine (chart_position_eq ι S c p ⟨r, hr.1⟩ ⟨s', hs'c⟩).trans ?_
      rw [hpt]
      exact (Sm.slice _).apply_symm_apply x
    exact congrArg (SpaceTime.mk ⟨r, hrL⟩) ((Sm.slice ⟨r, hrL⟩).symm_apply_eq.mpr hx.symm)
  · intro φ hφ s
    obtain ⟨c, rfl⟩ := (hφ : φ ∈ range RegularChart.toRegularPartChart)
    have hmem : ∀ y : c.Carrier, Sm.slice ⟨s, c.times_subset s.2.1⟩ (c.slice ⟨s, s.2.1⟩ y) ∈
        range S.ι := fun y =>
      (hreg ⟨s, c.times_subset s.2.1⟩ (c.slice ⟨s, s.2.1⟩ y)).mp
        (c.toRegularPartChart (y, s)).2
    choose ψ hψ using hmem
    refine ⟨ψ, fun y => hψ y, fun p => ?_⟩
    obtain ⟨U, hU, hd⟩ := c.localIsometry ⟨s, s.2.1⟩ p
    refine ⟨U, hU, fun a ha b hb => ?_⟩
    calc riemannianEDistOf (c.metric s) a b
        = edist (c.slice ⟨s, s.2.1⟩ a) (c.slice ⟨s, s.2.1⟩ b) := (hd a ha b hb).symm
      _ = edist (Sm.slice ⟨s, c.times_subset s.2.1⟩ (c.slice ⟨s, s.2.1⟩ a))
          (Sm.slice ⟨s, c.times_subset s.2.1⟩ (c.slice ⟨s, s.2.1⟩ b)) :=
        ((Sm.slice _).edist_eq _ _).symm
      _ = edist (S.ι (ψ a)) (S.ι (ψ b)) := by rw [hψ a, hψ b]
      _ = riemannianEDistOf S.g (ψ a) (ψ b) := S.edist_eq _ _

end RicciFlow.Bamler.Structure
