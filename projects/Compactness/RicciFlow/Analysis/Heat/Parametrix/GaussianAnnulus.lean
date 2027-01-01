/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import RicciFlow.Analysis.Heat.Parametrix.GaussianCausal

/-!
# Causal Gaussian regularity on positive-phase regions

A fixed positive lower bound for the actual phase permits every real time
power. The proof constructs a genuine smooth inverse-power Gaussian factor,
using Mathlib's polynomial expNegInvGlue theorem, and exactly rewrites the
causal function before applying GaussianCausal with a larger exponent.
Both finite regularity and actual vanishing exterior/boundary jets follow.

The open annular region and its phase lower bound remain actual input data.
This module does not produce a geometric phase, cutoff error, or heat kernel.
The domain universe is unrestricted; the zero-extension theorem transports
its internal derivative induction through linear isometries.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace HeatParametrix

private def smoothInversePowerGaussian (c : ℝ) (N : ℕ) (h : ℝ) : ℝ :=
  c⁻¹ ^ N * ((Polynomial.X ^ N : Polynomial ℝ).eval (h / c)⁻¹ * expNegInvGlue (h / c))

private theorem smoothInversePowerGaussian_contDiff (c : ℝ) (N q : ℕ) :
    ContDiff ℝ q (smoothInversePowerGaussian c N) := by
  unfold smoothInversePowerGaussian
  exact contDiff_const.mul
    ((expNegInvGlue.contDiff_polynomial_eval_inv_mul (Polynomial.X ^ N)).comp
      (contDiff_id.div_const c))

private theorem smoothInversePowerGaussian_pos {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (N : ℕ) : smoothInversePowerGaussian c N h = h⁻¹ ^ N * Real.exp (-c / h) := by
  unfold smoothInversePowerGaussian
  simp only [Polynomial.eval_pow, Polynomial.eval_X, expNegInvGlue,
    ite_eq_right (not_le.mpr (div_pos hh hc)), inv_div]
  have he : -(c / h) = -c / h := by ring
  rw [he]
  rw [← mul_assoc, ← mul_pow]
  congr 2
  field_simp

private theorem causal_factorization {E : Type*} (S A : E × ℝ → ℝ)
    (a : ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    {z : E × ℝ | 0 < z.2}.indicator
        (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z) =
      {z : E × ℝ | 0 < z.2}.indicator
        (fun z => z.2 ^ (a + N) * Real.exp (-(S z - c) / z.2) *
          (smoothInversePowerGaussian c N z.2 * A z)) := by
  funext z
  by_cases hz : 0 < z.2
  · have hzm : z ∈ {w : E × ℝ | 0 < w.2} := hz
    rw [indicator_of_mem hzm, indicator_of_mem hzm, smoothInversePowerGaussian_pos hc hz,
      Real.rpow_add hz, Real.rpow_natCast]
    have hp : z.2 ^ N * z.2⁻¹ ^ N = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hz), one_pow]
    have he : Real.exp (-(S z - c) / z.2) * Real.exp (-c / z.2) =
        Real.exp (-S z / z.2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = z.2 ^ a * (z.2 ^ N * z.2⁻¹ ^ N) *
          (Real.exp (-(S z - c) / z.2) * Real.exp (-c / z.2)) * A z := by rw [hp, he]; ring
      _ = _ := by ring
  · have hzm : z ∉ {w : E × ℝ | 0 < w.2} := hz
    rw [indicator_of_notMem hzm, indicator_of_notMem hzm]

/-- An actual annular causal Gaussian is Cq for every real time exponent. -/
theorem contDiffOn_causal_gaussian_of_phase_lower_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (E × ℝ)} (hU : IsOpen U) {q : ℕ} {S A : E × ℝ → ℝ}
    (hS : ContDiffOn ℝ q S U) (hA : ContDiffOn ℝ q A U)
    {c : ℝ} (hc : 0 < c) (hSc : ∀ y ∈ U, 0 < y.2 → c ≤ S y) (a : ℝ) :
    ContDiffOn ℝ q ({z : E × ℝ | 0 < z.2}.indicator
      (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z)) U := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((q : ℝ) - a)
  rw [causal_factorization S A a hc N]
  apply HeatParametrix.contDiffOn_causal_gaussian hU (hS.sub contDiffOn_const)
  · exact ((smoothInversePowerGaussian_contDiff c N q).comp contDiff_snd).contDiffOn.mul hA
  · intro y hy ht
    exact sub_nonneg.mpr (hSc y hy ht)
  · linarith

/-- The actual annular exterior jets vanish despite arbitrary negative time powers. -/
theorem iteratedFDeriv_causal_gaussian_eq_zero_of_phase_lower_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (E × ℝ)} (hU : IsOpen U) {q : ℕ} {S A : E × ℝ → ℝ}
    (hS : ContDiffOn ℝ q S U) (hA : ContDiffOn ℝ q A U)
    {c : ℝ} (hc : 0 < c) (hSc : ∀ y ∈ U, 0 < y.2 → c ≤ S y) (a : ℝ)
    {x : E × ℝ} (hx : x ∈ U) (ht : x.2 ≤ 0) {k : ℕ} (hk : k ≤ q) :
    iteratedFDeriv ℝ k ({z : E × ℝ | 0 < z.2}.indicator
      (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z)) x = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((q : ℝ) - a)
  rw [causal_factorization S A a hc N]
  apply HeatParametrix.iteratedFDeriv_causal_gaussian_eq_zero hU (hS.sub contDiffOn_const)
    (((smoothInversePowerGaussian_contDiff c N q).comp contDiff_snd).contDiffOn.mul hA)
    (fun y hy ht => sub_nonneg.mpr (hSc y hy ht)) (by linarith) hx ht hk

end HeatParametrix
