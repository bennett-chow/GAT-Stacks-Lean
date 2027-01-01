/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.Interpolation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Power estimates for angular derivatives

Zhao–Zhu, *Rigidity of the Bryant Ricci soliton*, §2.2, use interpolation of
rescaled level metrics on a fixed sphere. We prove the interpolation estimate
on an ambient neighborhood of the unit sphere, uniform in the level parameter.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace BryantBlueprint

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform decay on some fixed open neighborhood of the unit sphere. -/
def AngularPowerBound (U : ℝ → E → F) (q : ℝ) : Prop :=
  ∃ d > 0, ∃ C ≥ 0, ∀ᶠ s : ℝ in atTop, ∀ x : E, |‖x‖ - 1| < d → ‖U s x‖ ≤ C * s ^ (-q)

/-- Smooth angular coefficients on a fixed shell for all sufficiently high levels. -/
def AngularSmooth (U : ℝ → E → F) : Prop :=
  ∃ d > 0, ∀ᶠ s : ℝ in atTop, ∀ x : E, |‖x‖ - 1| < d → ContDiffAt ℝ ∞ (U s) x

theorem AngularSmooth.fderiv {U : ℝ → E → F} (h : AngularSmooth U) :
    AngularSmooth (fun s => fderiv ℝ (U s)) := by
  obtain ⟨d, hd, hh⟩ := h
  exact ⟨d, hd, hh.mono fun s hs x hx => (hs x hx).fderiv_right (m := ∞) le_rfl⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem AngularPowerBound.mono {U : ℝ → E → F} {a b : ℝ} (h : AngularPowerBound U a)
    (hle : b ≤ a) : AngularPowerBound U b := by
  obtain ⟨d, hd, C, hC, hh⟩ := h
  refine ⟨d, hd, C, hC, ?_⟩
  filter_upwards [hh, eventually_ge_atTop (1 : ℝ)] with s hs hs₁
  exact fun x hx => (hs x hx).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hs₁ (neg_le_neg hle)) hC)

/-- The two-point interpolation step with the step length chosen to balance two
power bounds. All spatial estimates hold on a common shell after shrinking it. -/
theorem AngularPowerBound.fderiv_midpoint {U : ℝ → E → F} {a b : ℝ}
    (hu : AngularPowerBound U a) (hs : AngularSmooth U) (hab : b ≤ a)
    (h₂ : AngularPowerBound (fun s => fderiv ℝ (fderiv ℝ (U s))) b) :
    AngularPowerBound (fun s => fderiv ℝ (U s)) ((a + b) / 2) := by
  obtain ⟨d, hd, C, hC, hu⟩ := hu
  obtain ⟨e, he, K, hK, h₂⟩ := h₂
  obtain ⟨j, hj, hs⟩ := hs
  let c := min d (min e j) / 3
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc, 2 * C / c + K * c, by positivity, ?_⟩
  filter_upwards [hu, h₂, hs, eventually_ge_atTop (1 : ℝ)] with s hU hD hS hs₁
  intro x hx
  let k := (a - b) / 2
  let r := c * s ^ (-k)
  have hk : 0 ≤ k := by dsimp only [k]; linarith
  have hsp : 0 < s := zero_lt_one.trans_le hs₁
  have hr : 0 < r := mul_pos hc (Real.rpow_pos_of_pos hsp _)
  have hr' : r ≤ c := by
    apply mul_le_of_le_one_right hc.le
    exact Real.rpow_le_one_of_one_le_of_nonpos hs₁ (neg_nonpos.mpr hk)
  have hball (y : E) (hy : y ∈ closedBall x r) : |‖y‖ - 1| < min d (min e j) := by
    have hy' : ‖y - x‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hy
    have hdif := abs_norm_sub_norm_le y x
    have ht : |‖y‖ - 1| ≤ |‖y‖ - ‖x‖| + |‖x‖ - 1| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (‖y‖ - ‖x‖) (‖x‖ - 1)
    have h : |‖y‖ - 1| < 3 * c := by linarith only [ht, hdif, hy', hr', hx, hc]
    exact lt_of_lt_of_eq h (by dsimp only [c]; ring)
  have H := norm_fderiv_le_of_ball hr (mul_nonneg hC (Real.rpow_nonneg hsp.le _))
    (mul_nonneg hK (Real.rpow_nonneg hsp.le _))
    (fun y hy => hS y ((hball y hy).trans_le ((min_le_right ..).trans (min_le_right ..))))
    (fun y hy => hU y ((hball y hy).trans_le (min_le_left ..)))
    (fun y hy => hD y ((hball y hy).trans_le ((min_le_right ..).trans (min_le_left ..))))
  refine H.trans_eq ?_
  have h₁ : s ^ (-a) = s ^ (-(a+b)/2) * s ^ (-k) := by
    rw [← Real.rpow_add hsp]; congr 1; dsimp only [k]; ring
  have h₂' : s ^ (-b) * s ^ (-k) = s ^ (-(a+b)/2) := by
    rw [← Real.rpow_add hsp]; congr 1; dsimp only [k]; ring
  have hcoef : 2 * (C * s ^ (-a)) / r = (2 * C / c) * s ^ (-(a+b)/2) := by
    rw [h₁]
    dsimp only [r]
    field_simp [hc.ne', (Real.rpow_pos_of_pos hsp (-k)).ne']
  rw [hcoef, add_mul, show -((a+b)/2) = -(a+b)/2 by ring]
  congr 1
  change K * s ^ (-b) * (c * s ^ (-k)) = K * c * s ^ (-(a+b)/2)
  linear_combination K * c * h₂'

/-- Uniform bounds on every angular derivative, including the value. -/
def AngularBoundedJets (U : ℝ → E → F) : Prop :=
  ∀ j : ℕ, AngularPowerBound (fun s => iteratedFDeriv ℝ j (U s)) 0

theorem AngularBoundedJets.fderiv {U : ℝ → E → F} (h : AngularBoundedJets U) :
    AngularBoundedJets (fun s => fderiv ℝ (U s)) := by
  intro j
  obtain ⟨d, hd, C, hC, H⟩ := h (j + 1)
  refine ⟨d, hd, C, hC, ?_⟩
  filter_upwards [H] with s hs
  intro x hx
  simpa only [norm_iteratedFDeriv_fderiv] using hs x hx

private theorem AngularBoundedJets.value {U : ℝ → E → F} (h : AngularBoundedJets U) :
    AngularPowerBound U 0 := by
  obtain ⟨d, hd, C, hC, H⟩ := h 0
  refine ⟨d, hd, C, hC, ?_⟩
  filter_upwards [H] with s hs
  intro x hx
  simpa only [norm_iteratedFDeriv_zero] using hs x hx

private def interpolationFactor (n : ℕ) : ℝ := (n : ℝ) / (n + 2)

private theorem interpolationFactor_nonneg (n : ℕ) : 0 ≤ interpolationFactor n := by
  unfold interpolationFactor; positivity

private theorem interpolationFactor_le_one (n : ℕ) : interpolationFactor n ≤ 1 := by
  unfold interpolationFactor
  apply (div_le_one (by positivity)).mpr
  linarith

private theorem interpolationFactor_succ (n : ℕ) :
    interpolationFactor (n+1) ≤ (1 + interpolationFactor n ^ 2) / 2 := by
  unfold interpolationFactor
  push_cast
  have h₂ : 0 < (n : ℝ) + 2 := by positivity
  have h₃ : 0 < (n : ℝ) + 1 + 2 := by positivity
  field_simp
  nlinarith

private theorem angularPower_fderiv_approx (n : ℕ) :
    ∀ {F' : Type u} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (U : ℝ → E → F')
      {q : ℝ}, 0 ≤ q → AngularPowerBound U q → AngularSmooth U → AngularBoundedJets U →
      AngularPowerBound (fun s => fderiv ℝ (U s)) (interpolationFactor n * q) := by
  induction n with
  | zero =>
    intro F' _ _ U q hq hu hs hj
    simpa [interpolationFactor] using hj.fderiv.value
  | succ n ih =>
    intro F' _ _ U q hq hu hs hj
    let c := interpolationFactor n
    have hc : 0 ≤ c := interpolationFactor_nonneg n
    have hc' : c ≤ 1 := interpolationFactor_le_one n
    have h₁ := ih U hq hu hs hj
    have h₂ := ih (fun s => fderiv ℝ (U s)) (mul_nonneg hc hq) h₁ hs.fderiv hj.fderiv
    have hle : c * (c * q) ≤ q :=
      (mul_le_of_le_one_left (mul_nonneg hc hq) hc').trans (mul_le_of_le_one_left hq hc')
    apply (hu.fderiv_midpoint hs hle h₂).mono
    have h := mul_le_mul_of_nonneg_right (interpolationFactor_succ n) hq
    change interpolationFactor (n + 1) * q ≤ (q + c * (c * q)) / 2
    change interpolationFactor (n + 1) * q ≤ (1 + c ^ 2) / 2 * q at h
    linarith only [h]

/-- Arbitrarily small loss of power in the first angular derivative. -/
theorem AngularPowerBound.fderiv_of_boundedJets {U : ℝ → E → F} {q q' : ℝ} (hq : 0 < q)
    (hqq : q' < q) (hu : AngularPowerBound U q) (hs : AngularSmooth U)
    (hj : AngularBoundedJets U) : AngularPowerBound (fun s => fderiv ℝ (U s)) q' := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * q' / (q - q'))
  apply (angularPower_fderiv_approx n U hq.le hu hs hj).mono
  unfold interpolationFactor
  have h := (div_lt_iff₀ (sub_pos.mpr hqq)).mp hn
  have hd : 0 < (n : ℝ) + 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith only [h]

/-- All fixed angular derivatives retain every exponent strictly below the input
power. In particular a metric rate strictly above one half still has this strict
margin after taking any fixed number of angular derivatives. -/
theorem AngularPowerBound.iteratedFDeriv_of_boundedJets (j : ℕ) {U : ℝ → E → F} {q q' : ℝ}
    (hq : 0 < q) (hqq : q' < q) (hu : AngularPowerBound U q) (hs : AngularSmooth U)
    (hj : AngularBoundedJets U) :
    AngularPowerBound (fun s => iteratedFDeriv ℝ j (U s)) q' := by
  by_cases hq' : 0 ≤ q'
  · induction j generalizing F q with
    | zero =>
      obtain ⟨d, hd, C, hC, H⟩ := hu.mono hqq.le
      refine ⟨d, hd, C, hC, ?_⟩
      filter_upwards [H] with s hh
      intro x hx
      simpa only [norm_iteratedFDeriv_zero] using hh x hx
    | succ j ih =>
      let a := (q + q') / 2
      have ha : 0 < a := by dsimp only [a]; linarith
      have h₁ : a < q := by dsimp only [a]; linarith
      have h₂ : q' < a := by dsimp only [a]; linarith
      have hD := hu.fderiv_of_boundedJets hq h₁ hs hj
      obtain ⟨d, hd, C, hC, H⟩ := ih ha h₂ hD hs.fderiv hj.fderiv
      refine ⟨d, hd, C, hC, ?_⟩
      filter_upwards [H] with s hh
      intro x hx
      simpa only [norm_iteratedFDeriv_fderiv] using hh x hx
  · exact (hj j).mono (le_of_not_ge hq')

end BryantBlueprint
