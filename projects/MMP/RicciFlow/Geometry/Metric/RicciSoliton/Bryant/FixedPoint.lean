/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Forcing
import RicciFlow.Analysis.ODE.TriangularEuler.Contraction
import RicciFlow.Analysis.ODE.TriangularEuler.Bootstrap

/-! # Constructed local nonlinear Bryant integral solutions

The radius, bounds, actual forcing map and fixed point are all produced from
the real initial parameter. No nonlinear solution is assumed.
-/
noncomputable section
open Set
open scoped ContDiff Topology
namespace BryantProfile

private theorem small_radius {d e M L : ℝ} (hd : 0 < d) (he : 0 < e)
    (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ r : ℝ, 0 < r ∧ r ≤ d ∧ r * M ≤ e ∧ r * L ≤ 1 / 2 := by
  let r := min d (min (e / (M + 1)) (1 / (2 * (L + 1))))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrd : r ≤ d := min_le_left _ _
  have hrM : r ≤ e / (M + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hrL : r ≤ 1 / (2 * (L + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have h1 := (le_div_iff₀ (show 0 < M + 1 by positivity)).mp hrM
  have h2 := (le_div_iff₀ (show 0 < 2 * (L + 1) by positivity)).mp hrL
  exact ⟨r, hr, hrd, by nlinarith, by nlinarith⟩

/-- Every parameter and positive state radius produces a protected positive
interval and the unique actual continuous Green fixed point in that state ball. -/
theorem exists_fixedPoint (k : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ (d : ℝ) (hd : 0 < d),
      (∀ s : ℝ, |s| ≤ d → ∀ v : ℝ × ℝ × ℝ, ‖v‖ ≤ e →
        1 / 2 ≤ denominator k s v) ∧
      ∃ V : C(Icc (-d) d, ℝ × ℝ × ℝ), ‖V‖ ≤ e ∧
        (∀ s : Icc (-d) d, V s = TriangularEuler.green
          (fun t => forcing k t (IccExtend (neg_le_self hd.le) V t)) s) ∧
        (∀ W : C(Icc (-d) d, ℝ × ℝ × ℝ), ‖W‖ ≤ e →
          (∀ s : Icc (-d) d, W s = TriangularEuler.green
            (fun t => forcing k t (IccExtend (neg_le_self hd.le) W t)) s) → W = V) := by
  obtain ⟨d₀, M, L, hd₀, hM, hL, hbox, hlip⟩ := exists_uniform_forcing_bounds k he
  obtain ⟨d, hd, hdd, hdM, hdLhalf⟩ := small_radius hd₀ he hM hL
  have hdL : d * L < 1 := hdLhalf.trans_lt (by norm_num)
  have hden (s : ℝ) (hs : |s| ≤ d) (v : ℝ × ℝ × ℝ) (hv : ‖v‖ ≤ e) :
      1 / 2 ≤ denominator k s v := (hbox s (hs.trans hdd) v hv).1
  refine ⟨d, hd, hden, ?_⟩
  apply TriangularEuler.exists_green_fixedPoint hd.le he.le hM hL hdM hdL (forcing k)
  · apply (contDiffOn_forcing k).continuousOn.mono
    intro p hp
    have h := hden p.1 (abs_le.mpr hp.1) p.2
      (by simpa [Metric.mem_closedBall] using hp.2)
    change denominator k p.1 p.2 ≠ 0
    linarith
  · intro s hs v hv
    exact (hbox s ((abs_le.mpr hs).trans hdd) v hv).2.1
  · intro s hs v w hv hw
    exact hlip s ((abs_le.mpr hs).trans hdd) v w hv hw

end BryantProfile
