/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicPartialSlicePacking
import RicciFlow.VolumeDichotomy.Closing.OriginalClockFootpointStarBall

/-! # Actual compact native slices inside one original terminal window

Same-time contraction of the original kernel localizes every intrinsic
half ball. Thus neither whole-ball containment nor a limit volume floor
needs to be supplied at the compact-slice consumer.
-/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry MeasureTheory
open MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

section General
variable {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

private theorem original_window_contains_native_sliceBall
    (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h) (A : ℝ≥0)
    {d : ℝ} (nonnegative : 0 ≤ d) :
    let setting := P.original_strict_past_setting full conc
    let S := regularSpacetime setting.ordConnected_times (P.originalOpenPairs_nontrivial full)
      setting.regularPartsCompatible' none
    ∀ q : (P.originalOpenPairs none).flow.regularPart,
      (⟨⟨q.val.time, q.val.time.2.1⟩, q.val.point⟩ :
        (closedLimitStrictPast Q full).SpaceTime) ∈ closedPastPoleCoverWindow Q full p s A →
      ∀ z ∈ S.sliceBall q d,
        (⟨⟨z.val.time, z.val.time.2.1⟩, z.val.point⟩ :
          (closedLimitStrictPast Q full).SpaceTime) ∈
          closedPastPoleCoverWindow Q full p s (A + ⟨d, nonnegative⟩) := by
  intro setting S q inside z member
  rcases q with ⟨⟨t, y⟩, ry⟩
  rcases z with ⟨⟨u, x⟩, rx⟩
  have same : u = t := Subtype.ext member.1
  subst u
  let a : (P.originalOpenPairs none).times :=
    ⟨s, s.property, full.ge (mem_Iic.mpr s.property.le)⟩
  have before : a ≤ t := inside.1
  have window := Closing.ClosedPresentation.original_terminal_window_contains_clock_sliceBall P
    full p (setting.ordConnected_times none) (P.originalOpenPairs_nontrivial full none)
    (setting.regularPartsCompatible' none) a t t before before y y ry
    (B := 0) (d := d) le_rfl nonnegative inside
    (by simp only [wassersteinOnePrimal_self, ENNReal.ofReal_zero, le_refl]) x rx member
  simpa only [a, zero_add] using window

/-- One actual terminal star ball contains every prescribed native spatial
ball centered in the original terminal window. The enclosing radius is
chosen before the center and every point of its ball. -/
theorem exists_original_terminal_starBall_for_slice_balls
    (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h) (A : ℝ≥0)
    {d : ℝ} (nonnegative : 0 ≤ d) :
    let setting := P.original_strict_past_setting full conc
    let S := regularSpacetime setting.ordConnected_times (P.originalOpenPairs_nontrivial full)
      setting.regularPartsCompatible' none
    ∃ B : ℝ≥0, 0 < B ∧ ∀ q : (P.originalOpenPairs none).flow.regularPart,
      (⟨⟨q.val.time, q.val.time.2.1⟩, q.val.point⟩ :
        (closedLimitStrictPast Q full).SpaceTime) ∈ closedPastPoleCoverWindow Q full p s A →
      ∀ z ∈ S.sliceBall q d,
        (Q.flow.restrictSpaceTimeEquiv inter_subset_right z.val).val ∈
          Q.flow.starBall ⟨⟨h, full.ge (mem_Iic.mpr le_rfl)⟩, p⟩ B := by
  intro setting S
  obtain ⟨B, wide, base, encloses⟩ := Closing.exists_terminal_starBall_containing_same_window
    Q full p s (A + ⟨d, nonnegative⟩)
  refine ⟨B, zero_lt_one.trans_le wide, ?_⟩
  intro q inside z member
  have window := P.original_window_contains_native_sliceBall full conc p s A nonnegative
    q inside z member
  rw [starBall_eq_parabolicBall base]
  exact encloses _ window
end General

section Normalized
variable {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- Positive original chart radius in one prescribed terminal window gives
actual finite covering and compact native slice closure. The numerical
volume bound precedes every stable selection and pointwise extraction.
No spatial containment, limit volume, or common future lifetime is assumed. -/
theorem original_selected_compact_slice_in_terminal_window
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (p : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio (0 : ℝ)) (A : ℝ≥0)
    {b l R : ℝ} (positiveFloor : 0 < l) (positiveOuter : 0 < R)
    (small : (Module.finrank ℝ E : ℝ) * R < l)
    (testAge : (R / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2) (cap : b + R ^ 2 < 0) :
    let F := (P.originalOpenPairs none).flow
    let setting := P.original_strict_past_setting full conc
    let S := regularSpacetime setting.ordConnected_times (P.originalOpenPairs_nontrivial full)
      setting.regularPartsCompatible' none
    ∃ β > 0, ∀ (σ : ℕ → ℕ) (_strict : StrictMono σ)
      (_ : ∀ κ : ℕ → ℕ, StrictMono κ →
        P.originalSelectedSmoothLocus full conc (σ ∘ κ) =
          P.originalSelectedSmoothLocus full conc σ)
      (t : Iio (0 : ℝ)), (t : ℝ) ≤ b → ∀ Z : Set F.regularPart,
      Z ⊆ S.slice t →
      (∀ q ∈ Z, ∃ (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
          (P.originalOpenComparison.reindex (Option.map σ)) ∅)
        (x : K.lim.Carrier) (τ : K.lim.times), K.lim.toSpaceTime (x, τ) = q.val ∧
          ENNReal.ofReal l < P.originalAncientChartRadius σ K τ x) →
      (∀ q ∈ Z, (⟨⟨q.val.time, q.val.time.2.1⟩, q.val.point⟩ :
          (closedLimitStrictPast Q full).SpaceTime) ∈ closedPastPoleCoverWindow Q full p s A) →
      (∀ q ∈ Z, ENNReal.ofReal β ≤ S.sliceVolume t (S.sliceBall q (R / 8))) ∧
      (∃ C : Set F.regularPart, C ⊆ Z ∧ C.Finite ∧ Z ⊆ ⋃ q ∈ C, S.sliceBall q (R / 4)) ∧
      IsCompact (closure (((↑) : S.slice t → F.regularPart) ⁻¹' Z)) := by
  intro F setting S
  obtain ⟨B, positiveB, inside⟩ := P.exists_original_terminal_starBall_for_slice_balls
    full conc p s A (show 0 ≤ R / 8 by positivity)
  obtain ⟨β, positiveβ, finish⟩ := P.original_selected_compact_slice_of_partial_tubes hdim
    full pole conc p s A positiveFloor positiveOuter small testAge cap
  refine ⟨β, positiveβ, ?_⟩
  intro σ strict stable t below Z sameTime charts localized
  exact finish σ strict stable ⟨⟨0, full.ge (mem_Iic.mpr le_rfl)⟩, p⟩ B positiveB
    t below Z sameTime charts localized (fun q hq z hz => inside q (localized q hq) z hz)
end Normalized

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
