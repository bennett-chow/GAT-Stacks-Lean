/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionDensity
import RicciFlow.VolumeDichotomy.ClosedAgeWeightedPotentialOnSurvivingClockLine
import RicciFlow.VolumeDichotomy.ClosedClockLinePreventsEarlyDisappearance

/-! # Full short forward horizons from the distinguished physical clock inequality -/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- The actual distinguished density stays uniformly positive on the center clock
line up to every negative endpoint of an open unscathed parabolic neighborhood. -/
theorem distinguished_density_cannot_disappear_on_unscathed_ball {J : Set ℝ}
    (R : MetricFlowPair.{u} J) (times : R.times = Iio (0 : ℝ))
    (ord : R.times.OrdConnected) (nontriv : R.times.Nontrivial)
    (compat : ∀ φ ψ : R.flow.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (n : ℕ) (W : ℝ) (clock : ∀ (φ : R.flow.RegularChart) (q : ℝ) (y : φ.Carrier),
      q ∈ interior φ.times → ∃ d ≤ 0, HasDerivAt (fun r => ageWeightedClockPotentialValue n W r
        (pullFun φ id (nonterminalDensity ord R.conjugate) (r, y))) d q)
    (p : R.flow.regularPart) {r back T d : ℝ} (rp : 0 < r) (bp : 0 < back) (forward : 0 < T)
    (dp : 0 < d) (neg : (p.val.time : ℝ) + T < 0) :
    let S := R.flow.regularPartSpacetime ord nontriv compat
    S.IsOpenUnscathed p r back T →
      ¬ S.SupTendstoZero (S.sliceBall p d) ((p.val.time : ℝ) + T)
        (fun w => nonterminalDensity ord R.conjugate w.val) := by
  intro S safe
  let v := nonterminalDensity ord R.conjugate
  let t := (p.val.time : ℝ)
  have before : S.time p < t+T := lt_add_of_pos_right _ forward
  have survive : Ico (S.time p) (t+T) ⊆ S.survivalTimes p := by
    intro q hq
    apply safe.2 p (S.mem_sliceBall_self rp)
    exact ⟨⟨(sub_lt_self _ bp).trans_le hq.1,hq.2⟩,times.ge (hq.2.trans neg)⟩
  have density (q : ℝ) (hq : q ∈ Ico (S.time p) (t+T)) : 0 < v (S.survivalPoint p q).val := by
    let x := S.survivalPoint p q
    have tt : (x.val.time : ℝ) = q := (S.survivesTo_survivalPoint (survive hq)).time_eq
    have qneg := hq.2.trans neg
    apply nonterminalDensity_pos_of_mem_regularPart R ord x.property
    · exact ⟨q-1,times.ge (show q-1 < 0 by linarith),by rw [tt]; linarith⟩
    · exact ⟨q/2,times.ge (show q/2 < 0 by linarith),by rw [tt]; linarith⟩
  have law (q : ℝ) (hq : q ∈ Ico (S.time p) (t+T)) :=
    age_weighted_derivative_on_surviving_clock_line ord nontriv compat
      n W v p q (times.symm ▸ isOpen_Iio.mem_nhds (hq.2.trans neg))
      (survive hq) (fun φ y ht => clock φ q y ht)
  exact decreasing_clock_potential_excludes_disappearing_ball S p
    n W (fun w => v w.val) before neg dp survive density law

end RicciFlow.VolumeDichotomy
