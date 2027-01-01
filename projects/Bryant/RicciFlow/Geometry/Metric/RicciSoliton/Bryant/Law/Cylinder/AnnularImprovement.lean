/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.RadiusSelection
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.RicciCoefficient

/-! # The annular improvement modulo the Ricci mode

Zhao–Zhu, Theorem 4.3, and Law, Proposition 3.5, combine two geometric
inequalities: the annular maximum principle and a comparison of the outer
error with the error at a smaller radius obtained by a cylindrical blow-down.
This file proves the resulting improvement on an arbitrary family of normed
level spaces. In particular, vanishing of the optimal error is allowed. -/

noncomputable section
open Set Filter Topology

namespace BryantLaw

/-- A coefficient minimizing the distance to a fixed mode in one level space. -/
def bestCoefficient {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (h v : V) : ℝ :=
  Classical.choose (exists_minimizing_coefficient h v)

/-- Distance to the real line spanned by the comparison tensor, in the level norm. -/
def modeError {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (h v : V) : ℝ :=
  ‖h - bestCoefficient h v • v‖

theorem modeError_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (h v : V) (c : ℝ) :
    modeError h v ≤ ‖h - c • v‖ :=
  Classical.choose_spec (exists_minimizing_coefficient h v) c

/-- An annular maximum principle and an outer-boundary comparison with loss `D`
give one coefficient controlling the whole end. The comparison is only required
when the outer weighted error strictly dominates the inner one. -/
theorem exists_coefficient_of_outer_comparison
    {E : ℝ → Type*} [∀ r, NormedAddCommGroup (E r)] [∀ r, NormedSpace ℝ (E r)]
    (h v : ∀ r, E r) (w : ℝ → ℝ) {a α β C τ D : ℝ}
    (hαβ : α < β) (hτ : 0 < τ) (hτ' : τ < 1) (hgain : τ ^ α * D < 1)
    (hdec : ∀ᶠ r in atTop, ‖h r‖ ≤ C * r ^ (-β))
    (hw : ∀ r ≥ a, 0 ≤ w r) (hgap : ∃ b ≥ a, w a * ‖v a‖ < w b * ‖v b‖)
    (hann : ∀ s ≥ a, ∀ c : ℝ, ∀ r ∈ Icc a s, w r * ‖h r - c • v r‖ ≤
      max (w a * ‖h a - c • v a‖) (w s * ‖h s - c • v s‖))
    (houter : ∀ᶠ s in atTop, let c := bestCoefficient (h s) (v s)
      w a * ‖h a - c • v a‖ < w s * modeError (h s) (v s) →
        modeError (h (τ*s)) (v (τ*s)) ≤ D * modeError (h s) (v s)) :
    ∃ c : ℝ, ∀ r ≥ a, w r * ‖h r - c • v r‖ ≤ w a * ‖h a - c • v a‖ := by
  let A := fun r => modeError (h r) (v r)
  have hA : ∀ᶠ r in atTop, 0 ≤ A r ∧ A r ≤ C * r ^ (-β) := by
    filter_upwards [hdec] with r hr
    exact ⟨norm_nonneg _, (by simpa [A] using modeError_le (h r) (v r) 0 :
      A r ≤ ‖h r‖).trans hr⟩
  have good := frequently_power_improving_radii hαβ hτ hτ' hA
  apply exists_coefficient_of_annular_bounds h v hw hgap
  intro R
  obtain ⟨s, hs, hgs, hout⟩ :=
    frequently_atTop.mp (good.and_eventually houter) (max R a)
  let c := bestCoefficient (h s) (v s)
  have has : a ≤ s := (le_max_right _ _).trans hs
  have hinner : w s * A s ≤ w a * ‖h a - c • v a‖ := by
    by_contra! ho
    have hspos : 0 < A s := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonneg (hw a le_rfl) (norm_nonneg _)))
        (ho.trans_le (mul_nonpos_of_nonneg_of_nonpos (hw s has) hn))
    have hm := mul_le_mul_of_nonneg_left (hout ho) (Real.rpow_nonneg hτ.le α)
    have he : A s ≤ (τ ^ α * D) * A s := by
      simpa only [mul_assoc] using hgs.trans hm
    exact (not_lt_of_ge he) (by simpa using mul_lt_mul_of_pos_right hgain hspos)
  refine ⟨s, (le_max_left _ _).trans hs, c, fun r hr => ?_⟩
  exact (hann s has c r hr).trans (max_le le_rfl hinner)

private theorem weighted_error_tendsto {F : ℝ → ℝ} {n k : ℕ} {K : ℝ} (hk : k < n)
    (hF : ∀ᶠ r in atTop, 0 ≤ F r ∧ F r ≤ K * r ^ (-(n : ℝ))) :
    Tendsto (fun r => r ^ k * F r) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (show Tendsto (fun r : ℝ => K * r ^ (-((n : ℝ) - k)))
    atTop (𝓝 0) by simpa using
      (tendsto_rpow_neg_atTop (show 0 < (n : ℝ) - k by exact sub_pos.mpr (by exact_mod_cast hk)
        )).const_mul K)
  · filter_upwards [hF, eventually_ge_atTop (0 : ℝ)] with r hr hr₀
    exact mul_nonneg (pow_nonneg hr₀ k) hr.1
  · filter_upwards [hF, eventually_gt_atTop (0 : ℝ)] with r hr hr₀
    calc
      r ^ k * F r ≤ r ^ k * (K * r ^ (-(n : ℝ))) :=
        mul_le_mul_of_nonneg_left hr.2 (pow_nonneg hr₀.le _)
      _ = K * r ^ (-((n : ℝ) - k)) := by
        rw [show -((n : ℝ) - k) = (k : ℝ) + -(n : ℝ) by ring,
          Real.rpow_add hr₀, Real.rpow_natCast]
        ring

/-- When the comparison mode is bounded below at its natural inverse-radius
scale, the coefficients obtained at different powers coincide. The single
coefficient gives rapid decay for the squared norm, as used in Law's Lemma 3.7. -/
theorem exists_common_rapid_coefficient
    {E : ℝ → Type*} [∀ r, NormedAddCommGroup (E r)] [∀ r, NormedSpace ℝ (E r)]
    (h v : ∀ r, E r) {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hv : ∀ᶠ r in atTop, δ ≤ r * ‖v r‖)
    (hp : ∀ n : ℕ, N ≤ n → ∃ c K : ℝ, ∀ᶠ r : ℝ in atTop,
      ‖h r - c • v r‖ ≤ K * r ^ (-(n : ℝ))) :
    ∃ c : ℝ, ∀ k : ℕ, Tendsto (fun r : ℝ => r ^ k * ‖h r - c • v r‖ ^ 2) atTop (𝓝 0) := by
  have hrate {n : ℕ} {c K : ℝ}
      (hh : ∀ᶠ r in atTop, ‖h r - c • v r‖ ≤ K * r ^ (-(n : ℝ))) (k : ℕ) (hk : k < n) :
      Tendsto (fun r : ℝ => r ^ k * ‖h r - c • v r‖) atTop (𝓝 0) :=
    weighted_error_tendsto hk (hh.mono fun r hr => ⟨norm_nonneg _, hr⟩)
  obtain ⟨c, K, hc⟩ := hp (N+2) (by omega)
  refine ⟨c, fun k => ?_⟩
  obtain ⟨d, L, hd⟩ := hp (N+k+2) (by omega)
  have hcd : c = d := coefficient_unique_of_weighted_errors h v hδ
    ((eventually_ge_atTop (0 : ℝ)).and hv)
    (by simpa using hrate hc 1 (by omega)) (by simpa using hrate hd 1 (by omega))
  subst d
  have hzero : Tendsto (fun r => ‖h r - c • v r‖) atTop (𝓝 0) := by
    simpa using hrate hc 0 (by omega)
  simpa only [sq, ← mul_assoc, mul_zero] using (hrate hd k (by omega)).mul hzero

end BryantLaw
