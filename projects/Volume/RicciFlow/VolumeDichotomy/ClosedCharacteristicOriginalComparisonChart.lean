/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicRestrictionIdentification
import RicciFlow.VolumeDichotomy.ClosedCharacteristicOriginalWindowTail
import RicciFlow.VolumeDichotomy.ClosedCharacteristicWindowHeatDilation

/-! # The same original finite-window comparison chart on the direct closed rows -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry
open scoped Topology NNReal Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Honest admission of the original strict-past rows supplies exactly the
full direct closed-source window needed by the finite two-point heat law. -/
theorem original_closed_window_times_of_strict_past_window {a b : ℝ}
    (times : ∀ o, (restrictFamily P.originalOpenPairs (Ioo a b) o).times = Ioo a b)
    (o : Option ℕ) : (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b := by
  ext t
  constructor
  · intro ht
    exact ht.1.2
  · intro ht
    have old := ((times o).ge ht).2.2
    exact ⟨⟨(P.poleRows o).subset old, ht⟩, old⟩

/-- On the actual admitted original tail, the entire double-restricted
comparison chart is read on the direct closed-source window. Row indices,
poles, auxiliary flows and all comparison data are retained. -/
def original_window_chart_from_strict_past_window {a b : ℝ}
    (times : ∀ o, (restrictFamily P.originalOpenPairs (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => restrictFamily P.originalOpenPairs (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.originalOpenPairs) P.originalOpenComparison
        (Ioo a b)).reindex (Option.map σ)) ∅) :
    ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅ := by
  exact closedWindowConvergenceChart_erase_initial_restriction
    (fun o => P.poleRows (o.map σ)) (P.comparison.reindex (Option.map σ))
    (fun o => P.originalOpenTimes_subset (o.map σ))
    (show P.originalOpenTimes (Option.map σ none) ⊆ Iic h from Iio_subset_Iic_self)
    (fun o _ ht => ((times (o.map σ)).ge ht).1.1) K

/-- The conversion is the same comparison data, not a new chart witness.
This is the identity needed before applying the direct finite-window heat law. -/
theorem original_window_chart_from_strict_past_window_heq {a b : ℝ}
    (times : ∀ o, (restrictFamily P.originalOpenPairs (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => restrictFamily P.originalOpenPairs (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.originalOpenPairs) P.originalOpenComparison
        (Ioo a b)).reindex (Option.map σ)) ∅) :
    HEq (P.original_window_chart_from_strict_past_window times σ K) K := by
  exact closedWindowConvergenceChart_erase_initial_restriction_heq
    (fun o => P.poleRows (o.map σ)) (P.comparison.reindex (Option.map σ))
    (fun o => P.originalOpenTimes_subset (o.map σ))
    (show P.originalOpenTimes (Option.map σ none) ⊆ Iic h from Iio_subset_Iic_self)
    (fun o _ ht => ((times (o.map σ)).ge ht).1.1) K

/-- The limit native chart is retained under the same-row conversion. -/
theorem original_window_chart_from_strict_past_window_lim_heq {a b : ℝ}
    (times : ∀ o, (restrictFamily P.originalOpenPairs (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => restrictFamily P.originalOpenPairs (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.originalOpenPairs) P.originalOpenComparison
        (Ioo a b)).reindex (Option.map σ)) ∅) :
    HEq (P.original_window_chart_from_strict_past_window times σ K).lim K.lim := by
  exact closedWindowConvergenceChart_erase_initial_restriction_lim_heq
    (fun o => P.poleRows (o.map σ)) (P.comparison.reindex (Option.map σ))
    (fun o => P.originalOpenTimes_subset (o.map σ))
    (show P.originalOpenTimes (Option.map σ none) ⊆ Iic h from Iio_subset_Iic_self)
    (fun o _ ht => ((times (o.map σ)).ge ht).1.1) K

/-- The actual double-window chart lifted to its original strict-past flow. -/
def original_strict_past_window_chart_lift {a b : ℝ}
    (times : ∀ o, (restrictFamily P.originalOpenPairs (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => restrictFamily P.originalOpenPairs (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.originalOpenPairs) P.originalOpenComparison
        (Ioo a b)).reindex (Option.map σ)) ∅) :
    (P.originalOpenPairs none).flow.RegularChart := by
  have op : IsOpen (restrictFamily P.originalOpenPairs (Ioo a b) none).times :=
    (times none).symm ▸ isOpen_Ioo
  exact K.lim.liftTimeRestrictionOfLeftAccumulation (hJI := inter_subset_right)
    (op.preimage continuous_subtype_val)
    (fun t => isLeftAccumulationTime_of_isOpen op t.property)

section ZeroClock
variable {L₀ : ℝ} {Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P₀ : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L₀ Q₀)

/-- Erasing the preliminary row restriction preserves the whole lifted
native chart of the original strict past. In particular its image contains
exactly the same original points and poles. -/
theorem original_converted_window_lift_eq {a b : ℝ} (top : b ≤ 0)
    (times : ∀ o, (restrictFamily P₀.originalOpenPairs (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => restrictFamily P₀.originalOpenPairs (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P₀.originalOpenPairs) P₀.originalOpenComparison
        (Ioo a b)).reindex (Option.map σ)) ∅) :
    P₀.original_strict_past_window_chart_lift times σ K =
      closedWindowRegularChartLift top
        (P₀.original_closed_window_times_of_strict_past_window times none)
        (P₀.original_window_chart_from_strict_past_window times σ K).lim := by
  let O := P₀.originalOpenPairs none
  let R := restrictFamily P₀.originalOpenPairs (Ioo a b) none
  let T := restrictFamily P₀.poleRows (Ioo a b) none
  let K' := P₀.original_window_chart_from_strict_past_window times σ K
  have direct := P₀.original_closed_window_times_of_strict_past_window times
  let includeR : R.times ⊆ O.times := inter_subset_right
  let includeT : T.times ⊆ O.times := fun _ ht =>
    ⟨((direct none).le ht).2.trans_le top, ht.2⟩
  have opR : IsOpen R.times := (times none).symm ▸ isOpen_Ioo
  have opT : IsOpen T.times := (direct none).symm ▸ isOpen_Ioo
  have equal : R.times = T.times := (times none).trans (direct none).symm
  have same : HEq K.lim K'.lim :=
    (P₀.original_window_chart_from_strict_past_window_lim_heq times σ K).symm
  have eq := closedRegularChart_lift_eq_of_domain_eq O.flow includeR includeT equal
    (opR.preimage continuous_subtype_val) (opT.preimage continuous_subtype_val)
    (fun t => isLeftAccumulationTime_of_isOpen opR t.property)
    (fun t => isLeftAccumulationTime_of_isOpen opT t.property) K.lim K'.lim same
  simpa only [original_strict_past_window_chart_lift, closedWindowRegularChartLift,
    K', O, R, T, includeR, includeT] using eq
/-- A prescribed original point in the double-window atlas is represented
at the identical physical clock in the converted direct comparison chart.
This is the explicit original-point commuting statement used at both poles. -/
theorem original_converted_window_chart_represents_same_point {a b : ℝ} (top : b ≤ 0)
    (times : ∀ o, (restrictFamily P₀.originalOpenPairs (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => restrictFamily P₀.originalOpenPairs (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P₀.originalOpenPairs) P₀.originalOpenComparison
        (Ioo a b)).reindex (Option.map σ)) ∅)
    (op : IsOpen K.lim.times)
    (z : (restrictFamily P₀.originalOpenPairs (Ioo a b) none).flow.SpaceTime)
    (y : K.lim.Carrier) (t : K.lim.times) (hit : K.lim.toSpaceTime (y, t) = z) :
    let K' := P₀.original_window_chart_from_strict_past_window times σ K
    let φ := closedWindowRegularChartLift top
      (P₀.original_closed_window_times_of_strict_past_window times none) K'.lim
    ∃ y' : K'.lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior K'.lim.times,
      φ.toSpaceTime (y', ⟨_, interior_subset ht⟩) =
        (((P₀.originalOpenPairs none).flow.restrictSpaceTimeEquiv inter_subset_right z).val) := by
  intro K' φ
  let O := P₀.originalOpenPairs none
  let ψ := P₀.original_strict_past_window_chart_lift times σ K
  let x := (O.flow.restrictSpaceTimeEquiv inter_subset_right z).val
  have old : ψ.toSpaceTime (y, t) = x := by
    change (O.flow.restrictSpaceTimeEquiv inter_subset_right
      (K.lim.toSpaceTime (y, t))).val = x
    rw [hit]
    rfl
  have equal : ψ = φ := P₀.original_converted_window_lift_eq top times σ K
  have member : x ∈ range φ.toSpaceTime := by
    rw [← equal]
    exact ⟨(y, t), old⟩
  obtain ⟨⟨y', t'⟩, same⟩ := member
  have clock : (t' : ℝ) = z.time :=
    congrArg (fun p : O.flow.SpaceTime => (p.time : ℝ)) same
  have admitted : (z.time : ℝ) ∈ K'.lim.times := clock ▸ t'.property
  have eqTimes : K.lim.times = K'.lim.times :=
    congrArg (fun c : O.flow.RegularChart => c.times) equal
  have op' : IsOpen K'.lim.times := eqTimes ▸ op
  have interiorTime : (z.time : ℝ) ∈ interior K'.lim.times :=
    op'.interior_eq.symm ▸ admitted
  have equalTime : (⟨(z.time : ℝ), interior_subset interiorTime⟩ : K'.lim.times) = t' :=
    Subtype.ext clock.symm
  refine ⟨y', interiorTime, ?_⟩
  exact (congrArg (fun q => φ.toSpaceTime (y', q)) equalTime).trans same

end ZeroClock

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
