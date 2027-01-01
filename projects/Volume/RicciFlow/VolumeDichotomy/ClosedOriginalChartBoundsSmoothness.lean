/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.WitnessChartBoundsBelow
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses
import RicciFlow.Bamler.MetricFlow.PointConvergenceCongr

/-! # Actual chart bounds construct the original smooth-convergence witness

This is the independent witness construction from the pinned
SmoothSetTimeRestriction proof, without its later time-restriction API.
The original comparison and every regular clause are retained.
-/
noncomputable section
open Set Filter Topology Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P}
/-- Uniform actual chart bounds reconstruct a nonterminal smooth-convergence witness. -/
theorem original_isSmoothAt_of_eventually_chart_bounds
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

end RicciFlow.VolumeDichotomy
