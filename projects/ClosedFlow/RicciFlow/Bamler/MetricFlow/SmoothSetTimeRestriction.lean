/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.WitnessChartBoundsBelow
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses
import RicciFlow.Bamler.MetricFlow.RegularSliceDistanceRestriction
import RicciFlow.Bamler.MetricFlow.PairPointRestrictionSelection
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceRestriction
/-! # Actual smooth convergence under open-past time restriction
Uniform bounds on actual charts reconstruct Definition9.20 witnesses. Restricting
or lifting those charts preserves smoothness at the canonical corresponding
points strictly before a later ambient time. Finite early points are replaced
when needed; all eventual geometry and the exact limiting point are retained.
The terminal case is excluded explicitly by the later-time hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
universe u v
namespace Bamler.MetricFlow.SmoothConvergence
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P}
/-- Uniform actual chart bounds reconstruct a nonterminal smooth-convergence witness. -/
theorem isSmoothAt_of_eventually_chart_bounds
    (X : ∀ o, (P o).flow.SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) J)
    (htop : ∃ s ∈ I none, ((X none).time : ℝ) < s)
    {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hc : ∀ᶠ k in atTop, ∃ (ψ : (P (some k)).flow.RegularChart) (y : ψ.Carrier)
      (ht : ((X (some k)).time : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (y, ⟨_, ht⟩) = X (some k) ∧
      (ψ.toChartFlow y (X (some k)).time).Bounds r α ∧
      Icc (((X (some k)).time : ℝ) - r ^ 2) ((X (some k)).time + r ^ 2) ⊆ ψ.openTimes) :
    IsSmoothAt C J hI hIn hcompat (X none) := by
  have hall : ∀ᶠ k in atTop,
      X (some k) ∈ (P (some k)).flow.regularPart ∧
      RegularUnscathed hI hIn hcompat (some k) (X (some k)) (r / 2) ∧
      RegularCurvatureBound hI hIn hcompat (some k) (X (some k)) (r / 2) ∧
      ENNReal.ofReal α ≤ regularBallVolume hI hIn hcompat (some k) (X (some k)) (r / 2) := by
    filter_upwards [hc] with k hk
    obtain ⟨ψ, y, ht, he, hb, hw⟩ := hk
    exact he ▸ regularClauses_of_bounds hI hIn hcompat ψ y ht hr hb hw
  exact ⟨{
    scale := r / 2
    scale_pos := half_pos hr
    point := fun k => X (some k)
    converges := hx.congr_eventually (x := X)
      (y := extend (X none) (fun k => X (some k))) rfl (Eventually.of_forall fun _ => rfl)
    regular := hall.mono fun _ h => h.1
    unscathed := hall.mono fun _ h => h.2.1
    curvature := hall.mono fun _ h => h.2.2.1
    volume := (ENNReal.ofReal_pos.mpr hα).trans_le
      (le_liminf_of_le (by isBoundedDefault) (hall.mono fun _ h => h.2.2.2))
    terminal := fun hm => by
      obtain ⟨s, hs, hst⟩ := htop
      exact (not_le_of_gt hst (hm.2 hs)).elim }⟩

variable {T : ℝ}
local notation "Pₜ" =>
  (fun o => MetricFlowPair.restrict (J := Set.inter (I o) (Iio T)) (P o) inter_subset_left)
local notation "Cₜ" => MetricFlowPair.restrictIndexedCorrespondence P C (Iio T)
private theorem cut_open (o : Option ℕ) :
    IsOpen (Subtype.val ⁻¹' ((I o ∩ Iio T) ∩ (P o).times) : Set (P o).times) := by
  have he : (Subtype.val ⁻¹' ((I o ∩ Iio T) ∩ (P o).times) : Set (P o).times) =
      {t : (P o).times | (t : ℝ) < T} := by
    ext t
    exact ⟨fun h => h.1.2, fun h => ⟨⟨(P o).subset t.2, h⟩, t.2⟩⟩
  exact he.symm ▸ isOpen_lt continuous_subtype_val continuous_const
private theorem cut_left (hS : Setting P C J H) (o : Option ℕ)
    (t : ↥((I o ∩ Iio T) ∩ (P o).times)) :
    IsLeftAccumulationTime ((I o ∩ Iio T) ∩ (P o).times) t := by
  apply isLeftAccumulationTime_of_ordConnected
    (((hS.ordConnected o).inter ordConnected_Iio).inter (hS.ordConnected_times o)) t
  obtain ⟨s, hs, hst⟩ := hS.leftOpen o t t.2.1.1
  exact ⟨⟨s, ⟨hs, hst.trans t.2.1.2⟩, hS.fullyDefined o hs⟩, hst⟩
/-- Actual smoothness is preserved and reflected by the canonical strict-past restriction. -/
theorem isSmoothAt_restrictOpenPast_iff (hS : Setting P C J H)
    (hI' : ∀ o, (Pₜ o).times.OrdConnected) (hIn' : ∀ o, (Pₜ o).times.Nontrivial)
    (hcompat' : RegularPartsCompatible Pₜ) (x : (Pₜ none).flow.SpaceTime)
    (htop : ∃ s ∈ I none, (x.time : ℝ) < s) :
    IsSmoothAt Cₜ (J ∩ Iio T) hI' hIn' hcompat' x ↔
      IsSmoothAt C J hI hIn hcompat
        ((P none).flow.restrictSpaceTimeEquiv inter_subset_right x).val := by
  let incl := fun o (z : (Pₜ o).flow.SpaceTime) =>
    ((P o).flow.restrictSpaceTimeEquiv inter_subset_right z).val
  have htop' : ∃ s ∈ I none ∩ Iio T, (x.time : ℝ) < s := by
    obtain ⟨s, hs, hxs⟩ := htop
    obtain ⟨a, hxa, ham⟩ := exists_between (lt_min hxs x.time.2.1.2)
    exact ⟨a, ⟨(hS.ordConnected none).out x.time.2.1.1 hs
      ⟨hxa.le, (ham.trans_le (min_le_left _ _)).le⟩,
      ham.trans_le (min_le_right _ _)⟩, hxa⟩
  constructor
  · rintro ⟨w⟩
    let Y := extend (P := Pₜ) x w.point
    let X := fun o => incl o (Y o)
    have hx : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) J :=
      (MetricFlowPair.restrictCorrespondence_pointConvergesWithin_iff_of_eventually_eq
        P C T X J Y rfl (Eventually.of_forall fun _ => rfl)).mp w.converges
    obtain ⟨r, α, hr, hα, hc⟩ := w.exists_eventually_uniform_chart_bounds_window_below
      (hS.restrictOpenPast T) htop' x.time.2.1.2
    apply isSmoothAt_of_eventually_chart_bounds (hI := hI) (hIn := hIn)
      (hcompat := hcompat) X hx htop hr hα
    filter_upwards [hc] with k hk
    obtain ⟨ψ, y, ht, _, he, hb, hw⟩ := hk
    let φ := ψ.liftTimeRestrictionOfLeftAccumulation (hJI := inter_subset_right)
      (cut_open (P := P) (some k))
      (cut_left hS (some k))
    refine ⟨φ, y, ht, ?_, hb, ?_⟩
    · exact congrArg (incl (some k)) he
    · have htimes : φ.openTimes = ψ.openTimes :=
        ψ.liftTimeRestrictionOfLeftAccumulation_openTimes (hJI := inter_subset_right)
          (cut_open (P := P) (some k)) (cut_left hS (some k))
      rw [htimes]
      exact hw.trans inter_subset_left
  · rintro ⟨w⟩
    obtain ⟨r, α, hr, hα, hc⟩ := w.exists_eventually_uniform_chart_bounds_window_below
      hS htop x.time.2.1.2
    have hne : ∀ k, ∃ s ∈ (P (some k)).times, s < T := by
      intro k
      obtain ⟨s, hs⟩ := (hIn' (some k)).nonempty
      exact ⟨s, hs.2, hs.1.2⟩
    obtain ⟨Y, h0, he, hy⟩ :=
      MetricFlowPair.exists_restrictCorrespondence_pointConvergesWithin_of_lt
        P C T (extend (incl none x) w.point) J x.time.2.1.2 hne w.converges
    have hy0 : Y none = x := by
      apply ((P none).flow.restrictSpaceTimeEquiv inter_subset_right).injective
      exact Subtype.ext h0
    rw [← hy0]
    apply isSmoothAt_of_eventually_chart_bounds (hI := hI') (hIn := hIn')
      (hcompat := hcompat') Y hy (hy0.symm ▸ htop') hr hα
    filter_upwards [hc, he] with k hk hkY
    change incl (some k) (Y (some k)) = w.point k at hkY
    rw [← hkY] at hk
    obtain ⟨ψ, y, ht, _, happ, hb, hw⟩ := hk
    let φ : (Pₜ (some k)).flow.RegularChart := ψ.restrictFlowTime inter_subset_right
      (((hS.ordConnected (some k)).inter ordConnected_Iio).inter
        (hS.ordConnected_times (some k)))
      (cut_open (P := P) (some k)) (cut_left hS (some k))
    have ht' : ((Y (some k)).time : ℝ) ∈ φ.times := ⟨ht, (Y (some k)).time.2⟩
    refine ⟨φ, y, ht', ?_, hb, ?_⟩
    · apply ((P (some k)).flow.restrictSpaceTimeEquiv inter_subset_right).injective
      exact Subtype.ext happ
    · have htimes : φ.openTimes = ψ.openTimes ∩ (Pₜ (some k)).times :=
        ψ.restrictFlowTime_openTimes inter_subset_right
          (((hS.ordConnected (some k)).inter ordConnected_Iio).inter
            (hS.ordConnected_times (some k)))
          (cut_open (P := P) (some k)) (cut_left hS (some k))
      rw [htimes]
      intro s hs
      have h := hw hs
      exact ⟨h.1, ⟨(P (some k)).subset (ψ.times_subset h.1.1), h.2⟩,
        ψ.times_subset h.1.1⟩

end Bamler.MetricFlow.SmoothConvergence

