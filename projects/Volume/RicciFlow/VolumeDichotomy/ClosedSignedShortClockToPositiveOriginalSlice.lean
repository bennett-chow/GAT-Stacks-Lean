/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedUniformTubeOnChartRadiusSuperlevel
import RicciFlow.VolumeDichotomy.ClosedReversibleClockInParabolicTube
import RicciFlow.VolumeDichotomy.ClosedOriginalRadiusPhaseOnCoveredClock

/-! # A signed short clock path to a positive-radius point of a fixed slice -/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option maxHeartbeats 1500000 in
-- The common duration is chosen before the charts, comparison subsequence or endpoints.
/-- At a chart point with original radius greater than 2l, either sign of a uniformly
short time displacement reaches an actual point with radius greater than l in the same
stable smooth locus. The inverse clock path reaches the original chart point. -/
theorem signed_short_clock_to_positive_original_slice
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    {b l : ℝ} (bh : b < 0) (hl : 0 < l) :
    let cc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ conc
    let A := P.original_strict_past_setting full cc
    let S := regularSpacetime A.ordConnected_times (P.originalOpenPairs_nontrivial full)
      A.regularPartsCompatible' none
    ∃ δ > 0, ∀ (σ : ℕ → ℕ) (_ : StrictMono σ)
      (_ : ∀ κ : ℕ → ℕ, StrictMono κ →
        P.originalSelectedSmoothLocus full cc (σ ∘ κ) = P.originalSelectedSmoothLocus full cc σ)
      {ι : Type} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (_ : ∀ z ∈ P.originalSelectedSmoothLocus full cc σ, ∃ j, ∃ y : (K j).lim.Carrier,
        ∃ ht : (z.time : ℝ) ∈ interior (K j).lim.times,
          (K j).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = z)
      (R : (P.originalOpenPairs none).flow.SpaceTime → ℝ≥0∞)
      (_ : ∀ j (y : (K j).lim.Carrier) u, R ((K j).lim.toSpaceTime (y, u)) =
        P.originalAncientChartRadius σ (K j) u y)
      (j : ι) (x : (K j).lim.Carrier) (t : (K j).lim.times),
      (t : ℝ) ≤ b → ENNReal.ofReal (2 * l) < P.originalAncientChartRadius σ (K j) t x →
      ∀ q : (P.originalOpenPairs none).times, |(t : ℝ) - q| < δ →
        let z := (K j).lim.toSpaceTime (x, t)
        ∃ reg : z ∈ (P.originalOpenPairs none).flow.regularPart,
          let p := (⟨z, reg⟩ : (P.originalOpenPairs none).flow.regularPart)
          let y := S.survivalPoint p q
          S.SurvivesTo p q y ∧ S.SurvivesTo y t p ∧
          y.val ∈ P.originalSelectedSmoothLocus full cc σ ∧ ENNReal.ofReal l < R y.val := by
  intro cc A S
  obtain ⟨r,rp,tubes⟩ := P.uniform_full_tube_on_original_chart_radius_superlevel
    hdim full pole conc h17 hthree hε good W anchor bh (mul_pos (by norm_num : (0:ℝ)<2) hl)
  let C := (2 * ((Module.finrank ℝ E : ℝ)^2+1)) / (3*l^2)
  have cp : 0 < C := by dsimp only [C]; positivity
  let δ := min (r^2) (1/C)
  refine ⟨δ,lt_min (sq_pos_of_pos rp) (div_pos zero_lt_one cp),?_⟩
  intro σ mono stable ι K cover R identify j x t tb high q near z
  obtain ⟨reg,covered,safe,_⟩ := tubes σ mono stable (K j) x t tb high
  let p := (⟨z,reg⟩ : (P.originalOpenPairs none).flow.regularPart)
  have tp : S.time p = (t:ℝ) := rfl
  have bound := abs_lt.mp (near.trans_le (min_le_left _ _))
  have skew : (q:ℝ) ∈ Ioo (S.time p-r^2) (S.time p+r^2) := by
    rw [tp]
    exact ⟨by linarith [bound.2],by linarith [bound.1]⟩
  obtain ⟨path,inverse,through⟩ := reversible_clock_inside_unscathed_tube S p rp
    (sq_pos_of_pos rp) (sq_pos_of_pos rp) safe skew q.property
  have doneAt (s : ℝ) (hs : s ∈ uIcc (t:ℝ) q) : s ∈ S.survivalTimes p := by
    apply RicciFlowSpacetime.mem_survivalTimes_of_mem_uIcc path.mem_survivalTimes
    exact hs
  have member (s : ℝ) (hs : s ∈ uIcc (t:ℝ) q) :
      (S.survivalPoint p s).val ∈ P.originalSelectedSmoothLocus full cc σ :=
    covered ⟨_,through s hs,rfl⟩
  have chartAt (s : ℝ) (hs : s ∈ uIcc (t : ℝ) q) (v : ℝ)
      (eq : ((S.survivalPoint p s).val.time : ℝ) = v) :
      ∃ i, ∃ y : (K i).lim.Carrier, ∃ openTime : v ∈ interior (K i).lim.times,
        (K i).lim.toSpaceTime (y, ⟨v, interior_subset openTime⟩) = (S.survivalPoint p s).val := by
    subst v
    exact cover _ (member s hs)
  have law := P.original_radius_phase_modulus_on_covered_clock full cc σ K R identify hl p t q
    (fun _ h => doneAt _ h) (fun s hs => chartAt s hs s (S.time_survivalPoint (doneAt s hs)))
  have self : S.survivalPoint p t = p := tp ▸ S.survivalPoint_time p
  have start : ENNReal.ofReal (2*l) ≤ R (S.survivalPoint p t).val := by
    rw [self]
    exact high.le.trans_eq (identify j x t).symm
  have short : C * |(t:ℝ)-q| < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ cp).mp (near.trans_le (min_le_right _ _))
  refine ⟨reg,path,inverse,member _ right_mem_uIcc,?_⟩
  exact transported_radius_gt_of_clock_phase_modulus (fun s => R (S.survivalPoint p s).val)
    hl C t q start short law

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
