/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ComplexContact
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithms of regularized section norms

At a zero the regularized logarithm is minimal. Elsewhere support
the log of the sum by a tangent line in the unregularized logarithm.
This avoids any estimate for the first derivative of the section.
-/

open Filter InnerProductSpace Laplacian
open scoped Topology

namespace Real

/-- The supporting slope belongs to the unit interval. -/
theorem log_exp_add_support {δ : ℝ} (hd : 0 < δ) (a : ℝ) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ ∀ t,
      log (exp a + δ) + w * (t - a) ≤ log (exp t + δ) := by
  let w := exp a / (exp a + δ)
  have denom : 0 < exp a + δ := by positivity
  have wn : 0 ≤ w := by unfold w; positivity
  have wo : w ≤ 1 := (div_le_one denom).mpr (by linarith)
  refine ⟨w, wn, wo, fun t => ?_⟩
  have h := convexOn_exp.2 (Set.mem_univ (t - a)) (Set.mem_univ 0)
    wn (sub_nonneg.mpr wo) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
  rw [le_log_iff_exp_le (by positivity), exp_add, exp_log denom]
  refine (mul_le_mul_of_nonneg_left h denom.le).trans ?_
  rw [exp_sub]
  unfold w
  exact le_of_eq (by field_simp; ring)

/-- Transfer a lower Laplacian bound using a local support with a
constant slope between zero and one. -/
theorem laplacian_log_exp_add {δ C : ℝ} {f g : ℂ → ℝ} (hd : 0 < δ)
    (hc : 0 ≤ C) (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (eq : ∀ᶠ z in 𝓝 0, f z = log (exp (g z) + δ)) (lower : -C ≤ Δ g 0) :
    -C ≤ Δ f 0 := by
  obtain ⟨w, wn, wo, support⟩ := log_exp_add_support hd (g 0)
  have peak : IsLocalMax (w • g - f) 0 := by
    have center := eq.self_of_nhds
    filter_upwards [eq] with z hz
    change w * g z - f z ≤ w * g 0 - f 0
    rw [hz, center]
    linarith [support (g z)]
  have sm : ContDiffAt ℝ 2 (w • g) 0 := hg.const_smul w
  have test := peak.complex_laplacian_nonpos (sm.sub hf)
  rw [sm.laplacian_sub hf, laplacian_smul w hg, smul_eq_mul] at test
  linarith [mul_le_mul_of_nonneg_left lower wn, mul_le_mul_of_nonneg_right wo hc]

/-- Curvature of the local weight bounds the negative part even
at zeros. The smoothness hypothesis concerns the regularized function. -/
theorem divisor_laplacian_lower {δ C : ℝ} {s : ℂ → ℂ} {φ f : ℂ → ℝ}
    (hd : 0 < δ) (hc : 0 ≤ C) (hs : AnalyticAt ℂ s 0)
    (hφ : ContDiffAt ℝ 2 φ 0) (hf : ContDiffAt ℝ 2 f 0)
    (eq : ∀ᶠ z in 𝓝 0, f z = log (‖s z‖ ^ 2 * exp (-φ z) + δ))
    (upper : Δ φ 0 ≤ C) : -C ≤ Δ f 0 := by
  by_cases h : s 0 = 0
  · have peak : IsLocalMax ((fun _ : ℂ => (0 : ℝ)) - f) 0 := by
      have center := eq.self_of_nhds
      filter_upwards [eq] with z hz
      change 0 - f z ≤ 0 - f 0
      rw [hz, center, h, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, zero_add]
      exact sub_le_sub_left (log_le_log hd (le_add_of_nonneg_left (by positivity))) _
    have test := peak.complex_laplacian_nonpos (contDiffAt_const.sub hf)
    rw [contDiffAt_const.laplacian_sub hf, laplacian_const] at test
    simp only [Pi.zero_apply, zero_sub, neg_nonpos] at test
    exact (neg_nonpos.mpr hc).trans test
  let u := (2 : ℝ) • (fun z => log ‖s z‖)
  have hu : HarmonicAt u 0 := (hs.harmonicAt_log_norm h).const_smul
  refine laplacian_log_exp_add (g := u - φ) hd hc hf (hu.1.sub hφ) ?_ ?_
  · filter_upwards [eq, hs.continuousAt.eventually_ne h] with z hz hn
    change f z = log (exp (2 * log ‖s z‖ - φ z) + δ)
    rw [hz, sub_eq_add_neg, exp_add, two_mul, exp_add,
      exp_log (norm_pos_iff.mpr hn), sq]
  · rw [hu.1.laplacian_sub hφ, hu.2.eq_of_nhds, Pi.zero_apply]
    linarith

end Real
