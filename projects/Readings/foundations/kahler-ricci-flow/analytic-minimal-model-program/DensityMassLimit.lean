/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.EntropyPowers
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # What an integrable envelope buys on the resolution

One common majorant of a superlinear power controls the mass, all
fixed integer entropy moments, and the normalizing multiplier once
the limiting mass is positive.
-/

open Filter
open scoped Topology

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f : ℕ → X → ℝ} {g G : X → ℝ} {p : ℝ}

/-- Uniformly bound the unnormalized entropy moments. The zero-th
moment here is ordinary mass. -/
theorem entropy_envelope (hp : 1 < p) (ig : Integrable G μ)
    (hf : ∀ j, ∀ᵐ x ∂μ, 0 < f j x)
    (dom : ∀ j, ∀ᵐ x ∂μ, |f j x ^ p| ≤ G x) (k : ℕ) :
    ∃ B : X → ℝ, Integrable B μ ∧
      ∀ j, ∀ᵐ x ∂μ, ‖f j x * |Real.log (f j x)| ^ k‖ ≤ B x := by
  let c := (k.factorial : ℝ) / (p - 1) ^ k
  have hc : 0 ≤ c := div_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hp.le) _)
  refine ⟨_, (integrable_const (μ := μ) (k.factorial : ℝ)).add (ig.const_mul c), ?_⟩
  intro j
  filter_upwards [hf j, dom j] with x hx dh
  have h := Real.log_moment_between zero_lt_one hp hx k
  rw [Real.rpow_zero, Real.rpow_one, sub_zero, one_pow, div_one, mul_one] at h
  rw [Real.norm_of_nonneg (by positivity)]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((le_abs_self _).trans dh) hc))

/-- A countable sequence suffices for the normalizer. Pass to the
limit using the common envelope, then divide using positivity of
the limiting mass. The class volumes are allowed to vary. -/
theorem resolution_normalizer (hp : 1 < p) (ig : Integrable G μ)
    (mf : ∀ j, Measurable (f j)) (hf : ∀ j, ∀ᵐ x ∂μ, 0 < f j x)
    (dom : ∀ j, ∀ᵐ x ∂μ, |f j x ^ p| ≤ G x)
    (limit : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (g x)))
    (mass : 0 < ∫ x, g x ∂μ) {V : ℕ → ℝ} {v : ℝ}
    (vol : Tendsto V atTop (𝓝 v)) (hv : 0 < v) :
    Tendsto (fun j => V j / ∫ x, f j x ∂μ) atTop (𝓝 (v / ∫ x, g x ∂μ)) ∧
      ∃ R : ℝ, ∀ᶠ j in atTop, |Real.log (V j / ∫ x, f j x ∂μ)| ≤ R := by
  obtain ⟨B, ib, hb⟩ := entropy_envelope hp ig hf dom 0
  simp only [pow_zero, mul_one] at hb
  have cv := tendsto_integral_of_dominated_convergence B
    (fun j => (mf j).aestronglyMeasurable) ib hb limit
  have ratio := vol.div cv mass.ne'
  refine ⟨ratio, |Real.log (v / ∫ x, g x ∂μ)| + 1, ?_⟩
  exact ((ratio.log (div_pos hv mass).ne').abs.eventually
    (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le

end MeasureTheory
