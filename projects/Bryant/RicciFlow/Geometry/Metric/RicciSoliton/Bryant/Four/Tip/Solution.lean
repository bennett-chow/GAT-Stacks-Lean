/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Four.Tip.Forcing

/-! # Constructed local nonlinear Bryant integral solutions

The radius, bounds, actual forcing map and fixed point are all produced from
the real initial parameter. No nonlinear solution is assumed.
-/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace BryantFour.Tip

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
        (∀ s : Icc (-d) d, V s = BryantFour.Green.green
          (fun t => forcing k t (IccExtend (neg_le_self hd.le) V t)) s) ∧
        (∀ W : C(Icc (-d) d, ℝ × ℝ × ℝ), ‖W‖ ≤ e →
          (∀ s : Icc (-d) d, W s = BryantFour.Green.green
            (fun t => forcing k t (IccExtend (neg_le_self hd.le) W t)) s) → W = V) := by
  obtain ⟨d₀, M, L, hd₀, hM, hL, hbox, hlip⟩ := exists_uniform_forcing_bounds k he
  obtain ⟨d, hd, hdd, hdM, hdLhalf⟩ := small_radius hd₀ he hM hL
  have hdL : d * L < 1 := hdLhalf.trans_lt (by norm_num)
  have hden (s : ℝ) (hs : |s| ≤ d) (v : ℝ × ℝ × ℝ) (hv : ‖v‖ ≤ e) :
      1 / 2 ≤ denominator k s v := (hbox s (hs.trans hdd) v hv).1
  refine ⟨d, hd, hden, ?_⟩
  apply BryantFour.Green.exists_green_fixedPoint hd.le he.le hM hL hdM hdL (forcing k)
  · apply (contDiffOn_forcing k).continuousOn.mono
    intro p hp
    have h := hden p.1 (abs_le.mpr hp.1) p.2
      (by simpa [Metric.mem_closedBall] using hp.2)
    change denominator k p.1 p.2 ≠ 0
    linarith
  · intro s hs v hv
    exact (hbox s ((abs_le.mpr hs).trans hdd) v hv).2
  · intro s hs v w hv hw
    exact hlip s ((abs_le.mpr hs).trans hdd) v w hv hw

/-- Actual smooth local existence for every real parameter, with a protected
positive interval, prescribed initial value, integral identity and genuine
singular differential equation. -/
theorem exists_smooth_solution (k : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ (d : ℝ) (_ : 0 < d) (Y : ℝ → ℝ × ℝ × ℝ), Continuous Y ∧
      ContDiffOn ℝ ∞ Y (Ioo (-d) d) ∧ Y 0 = 0 ∧
      (∀ s ∈ Icc (-d) d, ‖Y s‖ ≤ e ∧ 1 / 2 ≤ denominator k s (Y s)) ∧
      EqOn Y (BryantFour.Green.green (fun s => forcing k s (Y s))) (Icc (-d) d) ∧
      (∀ s ∈ Ioo (-d) d, s • deriv Y s =
        BryantFour.Green.linearPart (Y s) + s • forcing k s (Y s)) := by
  obtain ⟨d, hd, hden, V, hnorm, heq, _⟩ := exists_fixedPoint k he
  let Y : ℝ → ℝ × ℝ × ℝ := IccExtend (neg_le_self hd.le) V
  let F : ℝ → ℝ × ℝ × ℝ := fun s => forcing k s (Y s)
  have hY : Continuous Y := V.continuous.Icc_extend'
  have hYnorm (s : ℝ) (hs : s ∈ Icc (-d) d) : ‖Y s‖ ≤ e := by
    dsimp only [Y]
    rw [IccExtend_of_mem (neg_le_self hd.le) _ hs]
    exact (V.norm_coe_le_norm _).trans hnorm
  have hYden (s : ℝ) (hs : s ∈ Icc (-d) d) :
      1 / 2 ≤ denominator k s (Y s) := hden s (abs_le.mpr hs) _ (hYnorm s hs)
  have hEq : EqOn Y (BryantFour.Green.green F) (Icc (-d) d) := by
    intro s hs
    dsimp only [Y]
    rw [IccExtend_of_mem (neg_le_self hd.le) _ hs]
    exact heq ⟨s, hs⟩
  have hzero : Y 0 = 0 := (hEq ⟨by linarith, hd.le⟩).trans (BryantFour.Green.green_zero F)
  have hF : ContinuousOn F (Icc (-d) d) := by
    apply (contDiffOn_forcing k).continuousOn.comp (continuousOn_id.prodMk hY.continuousOn)
    intro s hs
    change denominator k s (Y s) ≠ 0
    have hh := hYden s hs
    linarith
  have hgerm {s : ℝ} (hs : s ∈ Ioo (-d) d) : Y =ᶠ[𝓝 s] BryantFour.Green.green F := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact hEq ⟨ht.1.le, ht.2.le⟩
  have hsmooth : ContDiffOn ℝ ∞ Y (Ioo (-d) d) := by
    apply BryantFour.Green.contDiffOn_of_eq_green (neg_lt_zero.mpr hd) hd hY.continuousOn
    · intro s hs
      apply contDiffAt_forcing
      have hh := hYden s ⟨hs.1.le, hs.2.le⟩
      linarith
    · exact hEq.mono Ioo_subset_Icc_self
  have hEuler (s : ℝ) (hs : s ∈ Ioo (-d) d) :
      s • deriv Y s = BryantFour.Green.linearPart (Y s) + s • forcing k s (Y s) := by
    have hh := BryantFour.Green.green_euler_equation_Icc (neg_nonpos.mpr hd.le) hd.le hF hs
    rw [← (hgerm hs).deriv_eq, ← (hgerm hs).eq_of_nhds] at hh
    exact hh
  exact ⟨d, hd, Y, hY, hsmooth, hzero, fun s hs => ⟨hYnorm s hs, hYden s hs⟩, hEq, hEuler⟩

/-- The actual divided-variable solution on a protected positive interval,
with its prescribed value at zero. -/
theorem exists_smooth_divided_solution (k : ℝ) :
    ∃ (d : ℝ) (_ : 0 < d) (u : ℝ → ℝ × ℝ × ℝ), Continuous u ∧
      ContDiffOn ℝ ∞ u (Ioo (-d) d) ∧ u 0 = initial k ∧
      (∀ s ∈ Icc (-d) d, 1 / 2 ≤ 1 + s * (u s).1) ∧
      (∀ s ∈ Ioo (-d) d, s • deriv u s = linearPart (u s) + s • nonlinear s (u s)) := by
  obtain ⟨d, hd, Y, hY, hYs, hY0, hbound, _, heq⟩ :=
    exists_smooth_solution k (by norm_num : (0 : ℝ) < 1)
  let u : ℝ → ℝ × ℝ × ℝ := fun s => initial k + coordinates.symm (Y s)
  have hsmooth : ContDiffOn ℝ ∞ u (Ioo (-d) d) :=
    contDiffOn_const.add (coordinates.symm.contDiff.comp_contDiffOn hYs)
  refine ⟨d, hd, u, continuous_const.add (coordinates.symm.continuous.comp hY),
    hsmooth, by simp [u, hY0], ?_, ?_⟩
  · intro s hs
    exact (hbound s hs).2
  · intro s hs
    have hy := (hYs.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)
    have hu := (coordinates.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      hy.hasDerivAt).const_add (initial k)
    have hu' : deriv u s = coordinates.symm (deriv Y s) := hu.deriv
    rw [hu']
    have hh := congrArg coordinates.symm (heq s hs)
    simpa only [u, forcing, map_add, map_smul, linearPart_initial,
      linearPart_coordinates_symm, ContinuousLinearEquiv.symm_apply_apply, zero_add] using hh

end BryantFour.Tip
