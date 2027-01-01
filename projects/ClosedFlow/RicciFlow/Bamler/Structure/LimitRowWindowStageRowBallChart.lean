/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowStarDim
import RicciFlow.Bamler.Structure.LimitRowLocalChartsRadiusCapture

/-! # A compact window chart through a row point, and slice balls from row balls

Helpers of `LimitRowWindowStageRowBall.lean` (Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`,
proof of Claim 9.24.1).

* `LimitRow.exists_windowRegularChart_compact`: the identity chart of a window row through a
  point (the construction of `LimitRow.exists_windowRegularChart_dim`), whose manifold is the
  closed row manifold, hence compact, with the point's time relatively interior.
* `LimitRow.exists_mem_sliceBall_of_riemannianEDistOf_lt`: if `d_{g(T + t)}(z, y) < r`, the
  window point at time `t` over `y` lies in the slice ball `B(z, r)` of the regular part (ball
  capture `LimitRow.windowRegularChart_ball_capture` through the compact chart, and the chart
  bound of the chain distance).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Geometry.ModelChange
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A compact window chart through a row point**: the identity chart of the translated row
read in `ℝ^{dim E}` on `J' = (s₀, 0) ∩ (a, 0)` (`LimitRow.exists_windowRegularChart_dim`); its
manifold is the closed row manifold, and the point's time lies in `J'`, an open set. -/
theorem LimitRow.exists_windowRegularChart_compact [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (X : LimitRow.{u} E Y) (a : ℝ)
    (z : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.SpaceTime)
    (hz : X.shiftStart < z.time) :
    ∃ (ψ : (X.slabPair.restrict
        (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.RegularChart)
      (y : ψ.Carrier) (ht : (z.time : ℝ) ∈ ψ.openTimes),
      ψ.toSpaceTime (y, ⟨_, ht.1⟩) = z ∧ CompactSpace ψ.Carrier := by
  let J' : Set ℝ := Ioo X.shiftStart 0 ∩ Ioo a 0
  have hJ'o : IsOpen J' := isOpen_Ioo.inter isOpen_Ioo
  have hJ'c : OrdConnected J' := ordConnected_Ioo.inter ordConnected_Ioo
  have hJ's : J' ⊆ Icc X.shiftStart 0 := fun r hr => Ioo_subset_Icc_self hr.1
  have hJ'W : J' ⊆ (Icc X.shiftStart 0 ∩ Ioo a 0) ∩ Icc X.shiftStart 0 :=
    fun r hr => ⟨⟨hJ's hr, hr.2⟩, hJ's hr⟩
  have hJ'l : ∀ r ∈ J', ∃ s ∈ J', s < r := by
    intro r hr
    have h1 : max X.shiftStart a < r := max_lt hr.1.1 hr.2.1
    have h2 := le_max_left X.shiftStart a
    have h3 := le_max_right X.shiftStart a
    refine ⟨(max X.shiftStart a + r) / 2, ⟨⟨by linarith, by linarith [hr.1.2]⟩,
      ⟨by linarith, by linarith [hr.1.2]⟩⟩, by linarith⟩
  have htJ : (z.time : ℝ) ∈ J' := ⟨⟨hz, z.time.2.1.2.2⟩, z.time.2.1.2⟩
  have hflowE := X.shift_isRicciFlowOn.mono hJ's
  have hKE := X.shift_isEvolvingHeatKernelOn.mono hJ's
  have hflowR := (isRicciFlowOn_modelChanged X.shiftStart_lt X.shift_isRicciFlowOn).mono hJ's
  have hKR := (isEvolvingHeatKernelOn_modelChanged X.shift_isEvolvingHeatKernelOn
    X.shift_isRicciFlowOn.metric_local_extension).mono hJ's
  have hfull : ∀ r : J', (X.slabConjugate.probability ⟨r, hJ's r.2⟩ :
      Measure (X.slabFlow.Slice ⟨r, hJ's r.2⟩)).support = univ := by
    intro r
    rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _
      ⟨r, hJ's r.2⟩ ⟨0, X.isGreatest_slab.1⟩ r.2.1.2]
    unfold LimitRow.slabFlow metricFlowOfRicciFlowOn
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ ordConnected_Icc _ _ _
      (t := ⟨0, X.isGreatest_slab.1⟩) r.2.1.2
  let W := (X.slabPair.restrict (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow
  let iso3 : FlowIsometry (X.slabPair.flow.restrict hJ's) (W.restrict hJ'W) :=
    FlowIsometry.refl _
  let iso : FlowIsometry (metricFlowOfRicciFlowOn hJ'c hflowR hKR) (W.restrict hJ'W) :=
    ((modelChangeFlowIsometry hJ'c hflowE hKE hflowR hKR).trans
      (ofConjugateHeatFlowSupportFlowIsometry X.slabConjugate hJ's hfull).symm).trans iso3
  have hopen : IsOpen (Subtype.val ⁻¹' J' :
      Set ↥((Icc X.shiftStart 0 ∩ Ioo a 0) ∩ Icc X.shiftStart 0)) :=
    hJ'o.preimage continuous_subtype_val
  have hleft : ∀ r : J', IsLeftAccumulationTime J' r := by
    intro r
    apply MetricFlow.isLeftAccumulationTime_of_ordConnected hJ'c r
    obtain ⟨s, hs, hsr⟩ := hJ'l r r.2
    exact ⟨⟨s, hs⟩, hsr⟩
  let ψ : W.RegularChart :=
    ((regularChartOfRicciFlowOn hJ'c hJ'l hflowR hKR).mapFlowIsometry iso
      ).liftTimeRestrictionOfLeftAccumulation hopen hleft
  exact ⟨ψ, (z.point.val : ModelChanged E X.M),
    ⟨htJ, mem_nhdsWithin_of_mem_nhds (hJ'o.mem_nhds htJ)⟩, rfl,
    inferInstanceAs (CompactSpace X.M)⟩

/-- **Slice balls of the regular part from row balls.** Let `z` be a window point of a row past
`a > s₀` and `y` a row point with `d_{g(T + t(z))}(z, y) < r`. Then `z` is regular and the
window point at time `t(z)` over `y` lies in the slice ball `B(z, r)` of the regular part. -/
theorem LimitRow.exists_mem_sliceBall_of_riemannianEDistOf_lt [NeZero (Module.finrank ℝ E)]
    {Y : ℝ} (X : LimitRow.{u} E Y) (a : ℝ) (hlt : X.shiftStart < a)
    (hI : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).times.OrdConnected)
    (hIn : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).times.Nontrivial)
    (hc : ∀ φ ψ : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.RegularChart,
      φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (z : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.SpaceTime)
    (y : X.M) {r : ℝ}
    (hy : riemannianEDistOf (I := 𝓘(ℝ, E)) (X.S.base.metric (X.T + z.time))
      (show X.M from z.point.val) y < ENNReal.ofReal r) :
    ∃ hz : z ∈ (X.slabPair.restrict
        (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.regularPart,
      ∃ w : (X.slabPair.restrict
        (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.SpaceTime,
      ∃ hw : w ∈ (X.slabPair.restrict
        (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.regularPart,
      (⟨w, hw⟩ : (X.slabPair.restrict
          (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.regularPart) ∈
        ((X.slabPair.restrict (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)
          ).flow.regularPartSpacetime hI hIn hc).sliceBall ⟨z, hz⟩ r ∧
      (show X.M from w.point.val) = y := by
  have hzt : X.shiftStart < (z.time : ℝ) := hlt.trans z.time.2.1.2.1
  obtain ⟨ψ, p, hto, hψ, hcpt⟩ := X.exists_windowRegularChart_compact a z hzt
  set t : ψ.times := ⟨_, hto.1⟩ with htdef
  -- a radius `r₀ < r` above the distance
  obtain ⟨c, hc1, hc2⟩ := exists_between hy
  have hctop : c ≠ ⊤ := ne_top_of_lt hc2
  have hc0 : 0 < c := lt_of_le_of_lt bot_le hc1
  set r₀ : ℝ := c.toReal with hr₀def
  have hr₀ : 0 < r₀ := ENNReal.toReal_pos hc0.ne' hctop
  have hcr : ENNReal.ofReal r₀ = c := ENNReal.ofReal_toReal hctop
  have hK : IsCompact (riemannianClosedBallOf (ψ.metric t) p r₀) :=
    (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact
  have hpz : (show X.M from (ψ.slice t (id p)).val) = (show X.M from z.point.val) :=
    congrArg (fun w : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.SpaceTime =>
        (show X.M from w.point.val)) hψ
  have hid : IsLocalDiffeomorph (𝓡 ψ.dim) (𝓡 ψ.dim) ∞ (id : ψ.Carrier → ψ.Carrier) :=
    (Diffeomorph.refl (𝓡 ψ.dim) ψ.Carrier ∞).isLocalDiffeomorph
  have hy' : riemannianEDistOf (I := 𝓘(ℝ, E)) (X.S.base.metric (X.T + t))
      (show X.M from (ψ.slice t (id p)).val) y < ENNReal.ofReal (r₀ / Real.sqrt 1) := by
    rw [Real.sqrt_one, div_one, hcr, hpz]
    exact hc1
  obtain ⟨p', hp', hp'y⟩ := LimitRow.windowRegularChart_ball_capture X a hlt ψ t hid
    Function.injective_id (ψ.metric t) one_pos hr₀ hK (fun q _ v => by
      rw [localPullMetric_inner, mfderiv_id, one_mul]
      rfl) y hy'
  have hreg := fun q : ψ.Carrier => ψ.toSpacetimeChart_mem_regularPart (q, ⟨_, hto⟩)
  have hz : z ∈ (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.regularPart := by
    rw [← hψ]
    exact hreg p
  refine ⟨hz, ψ.toSpaceTime (p', t), hreg p', ⟨rfl, ?_⟩, hp'y⟩
  have hzeq : (⟨z, hz⟩ : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.regularPart) =
      ψ.toRegularPartChart (p, ⟨_, hto⟩) := Subtype.ext hψ.symm
  have h1 := (((X.slabPair.restrict (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)
    ).flow).regularPartSpacetime hI hIn hc).sliceEDist_le (φ := ψ.toRegularPartChart)
    ⟨ψ, rfl⟩ p p' ⟨_, hto⟩ rfl
  rw [hzeq]
  refine h1.trans_lt (lt_of_le_of_lt ?_ hc2)
  rw [← hcr]
  exact hp'

end RicciFlow.Bamler.Structure
