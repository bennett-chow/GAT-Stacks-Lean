/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.LengthVolume
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # Open balls for the orbifold length distance are path connected -/

noncomputable section
open Metric Set DifferentialGeometry
open scoped ENNReal

namespace BryantOrbifold

variable {X : Type*} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A}

private theorem joinedIn_of_chain (hd : ∀ x y, edist x y = g.lengthEDist x y)
    (o : X) (r : ℝ) {x y : X} {l : ℝ≥0∞} (c : g.ChainCost x y l) (hl : l ≠ ∞)
    (hr : dist o x + l.toReal < r) : JoinedIn (ball o r) x y := by
  induction c with
  | refl p => exact JoinedIn.refl (by simpa [mem_ball, dist_comm] using hr)
  | @prepend p u v y L tail ih =>
    let q := (A.chart p).project
    let a := r - dist o (q u)
    obtain ⟨h₁, h₂⟩ := ENNReal.add_ne_top.mp hl
    rw [ENNReal.toReal_add h₁ h₂] at hr
    have hD : (g.chartEDist p u v).toReal < a := by
      dsimp [a, q]
      linarith [ENNReal.toReal_nonneg (a := L)]
    have ha : 0 < a := ENNReal.toReal_nonneg.trans_lt hD
    let B := riemannianBallOf (g.lift p) u a
    have hu : u ∈ B := by
      change riemannianEDistOf _ u u < ENNReal.ofReal a
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr ha
    have hv : v ∈ B := (ENNReal.lt_ofReal_iff_toReal_lt h₁).mpr hD
    have hleg := ((isPathConnected_riemannianBallOf (g.lift p) u ha).joinedIn u hu v hv).map
      (A.chart p).continuous_project.continuousOn
    have hproj (w : (A.chart p).Domain) : edist (q u) (q w) ≤ g.chartEDist p u w :=
      (hd _ _).le.trans (g.lengthEDist_le_chartEDist _ _ _)
    have hinside : q '' B ⊆ ball o r := by
      rintro _ ⟨w, hw, rfl⟩
      have hw' : dist (q u) (q w) < a := edist_lt_ofReal.mp ((hproj w).trans_lt hw)
      rw [mem_ball, dist_comm]
      exact (dist_triangle o (q u) (q w)).trans_lt (by dsimp [a] at hw'; linarith)
    have huv : dist (q u) (q v) ≤ (g.chartEDist p u v).toReal := by
      simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using
        ENNReal.toReal_mono h₁ (hproj v)
    apply (hleg.mono hinside).trans (ih h₂ ?_)
    have htri := dist_triangle o (q u) (q v)
    dsimp [q] at huv htri
    linarith

/-- The open metric ball is path connected when the metric agrees with the
infimum of projected chart-path chain costs. This includes balls containing
orbifold singular points. -/
theorem RiemannianMetric.isPathConnected_ball (g : RiemannianMetric A)
    (hd : ∀ x y, edist x y = g.lengthEDist x y) (o : X) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball o r) := by
  refine ⟨o, mem_ball_self hr, fun q hq => ?_⟩
  have hdq : g.lengthEDist o q < ENNReal.ofReal r := by
    rw [← hd, edist_lt_ofReal, dist_comm]
    exact hq
  obtain ⟨l, hc, hl⟩ := sInf_lt_iff.mp hdq
  have hf := hl.trans_le (le_top : ENNReal.ofReal r ≤ ∞)
  apply joinedIn_of_chain hd o r hc hf.ne
  simpa only [dist_self, zero_add] using (ENNReal.lt_ofReal_iff_toReal_lt hf.ne).mp hl

end BryantOrbifold
