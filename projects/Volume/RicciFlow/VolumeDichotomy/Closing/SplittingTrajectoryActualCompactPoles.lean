/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryCompactPoleLocalization
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientPointConvergence
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq
import Mathlib.Geometry.Manifold.Metrizable

/-! # Common original ball for compact poles in the prescribed ancient atlas

The varying-coordinate convergence is produced by the actual common atlas.
It is reflected through the literal strict-past inclusion and transported
on the literal selected original rows when applying waiting localization.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

private def originalOpenSourceAnchor (k : ℕ) : (P.originalOpenPairs (some k)).flow.SpaceTime := by
  classical
  let t : (P.originalOpenPairs (some k)).times := ⟨-1 / 2, by
    change (-((P.depth k : ℝ) + 1) < -1 / 2 ∧ -1 / 2 < h) ∧
      (-((P.depth k : ℝ) + 1) ≤ -1 / 2 ∧ -1 / 2 ≤ h)
    have hd := Nat.cast_nonneg (α := ℝ) (P.depth k)
    constructor <;> constructor <;> linarith⟩
  exact ⟨t, Classical.choice ((P.originalOpenPairs (some k)).nonempty_slice t)⟩

/-- A compact set of later poles in one actual ancient comparison chart
has one radius and one source tail, with every actual embedded pole in the
original closed terminal ball. No free source localization premise remains. -/
theorem eventually_original_chart_compact_poles_in_terminal_ball
    (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (hterminal : Q.HasSingletonSlice h) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (s : K.lim.times) (A : Set K.lim.Carrier) (hA : IsCompact A) :
    ∃ R : ℝ≥0, 1 ≤ R ∧ ∀ᶠ i in atTop,
      ∃ hb : h - (R ^ 2 : ℝ≥0) ∈ (P.poleRows (some (σ i))).times,
      ∃ hs : (s : ℝ) ∈ (K.chart i).times, ∀ p ∈ A,
        P.originalOpenPoint (some (σ i))
          ((K.chart i).toSpaceTime (K.toCarrier i p, ⟨s, hs⟩)) ∈
        (P.poleRows (some (σ i))).flow.parabolicBall (P.terminalRow (σ i)) R hb := by
  classical
  let B := ↥A
  let : TopologicalSpace.MetrizableSpace K.lim.Carrier :=
    Manifold.metrizableSpace (𝓡 K.lim.dim) K.lim.Carrier
  let : CompactSpace B := isCompact_iff_compactSpace.mp hA
  let openSrc (i : ℕ) (p : K.lim.Carrier) :
      (P.originalOpenPairs (some (σ i))).flow.SpaceTime :=
    if hs : (s : ℝ) ∈ (K.chart i).times then
      (K.chart i).toSpaceTime (K.toCarrier i p, ⟨s, hs⟩)
    else P.originalOpenSourceAnchor (σ i)
  let src (i : ℕ) (p : B) := P.originalOpenPoint (some (σ i)) (openSrc i p.val)
  let lim (p : B) := P.originalOpenPoint none (K.lim.toSpaceTime (p.val, s))
  have hpast (p : B) : ((lim p).time : ℝ) < h := by
    change (s : ℝ) < h
    exact (K.lim.times_subset s.2).1
  have hseq (κ : ℕ → ℕ) (hκ : StrictMono κ) (q : ℕ → B) (p : B)
      (hq : Tendsto q atTop (𝓝 p)) :
      let X : ∀ (o : Option ℕ), (P.poleRows (o.map (σ ∘ κ))).flow.SpaceTime := fun o => match o with
        | none => lim p
        | some i => src (κ i) (q i)
      (P.comparison.reindex (Option.map (σ ∘ κ))).PointConvergesWithin
        (fun o => (X o).time) (fun o => (X o).point) ∅ := by
    let z : ∀ (o : Option ℕ), (P.originalOpenPairs (o.map (σ ∘ κ))).flow.SpaceTime :=
      fun o => match o with
      | none => K.lim.toSpaceTime (p.val, s)
      | some i => openSrc (κ i) (q i).val
    have hCI : ConvergesIff (fun o => P.originalOpenPairs (o.map (σ ∘ κ)))
        (P.originalOpenComparison.reindex (Option.map (σ ∘ κ))) ∅ K.lim
        (fun i => K.chart (κ i)) (fun i => K.toCarrier (κ i)) :=
      ConvergesIff.reindex_congr
        (show (Option.map σ ∘ Option.map κ) = Option.map (σ ∘ κ) from by
          funext o; cases o <;> rfl) HEq.rfl HEq.rfl HEq.rfl (K.converges_iff κ hκ)
    have hconv : (P.originalOpenComparison.reindex (Option.map (σ ∘ κ))).PointConvergesWithin
        (fun o => (z o).time) (fun o => (z o).point) ∅ := by
      apply (hCI p.val s (fun i => openSrc (κ i) (q i).val)).mpr
      refine ⟨fun i => ((q i).val, (s : ℝ)), ?_, ?_⟩
      · filter_upwards [hκ.tendsto_atTop.eventually K.eventually_embedding] with i hi
        have hs := hi.1 s.2
        refine ⟨hs, s.2, ?_⟩
        simp only [openSrc, dite_eq_left hs]
      · exact ((continuous_subtype_val.tendsto p).comp hq).prodMk_nhds tendsto_const_nhds
    have hclosed := P.original_strict_past_point_converges (σ ∘ κ) (hσ.comp hκ) z hconv
    exact hclosed
  obtain ⟨R, hR, hbound⟩ := P.eventually_original_compact_poles_in_terminal_ball
    full hH hterminal σ hσ src lim hpast hseq
  refine ⟨R, hR, ?_⟩
  filter_upwards [hbound, K.eventually_embedding] with i hi hemb
  obtain ⟨hb, hball⟩ := hi
  have hs := hemb.1 s.2
  refine ⟨hb, hs, ?_⟩
  intro p hp
  simpa only [src, openSrc, dite_eq_left hs] using hball ⟨p, hp⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
