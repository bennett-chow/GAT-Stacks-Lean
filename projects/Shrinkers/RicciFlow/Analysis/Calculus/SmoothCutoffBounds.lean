/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SmoothCutoff
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Support

/-! # Closed-support and derivative bounds for smooth scalar cutoffs

The support bound includes its boundary. One universal derivative constant
works for every translated and rescaled transition interval.
-/

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace Real

/-- The closed support of a descending cutoff of a continuous phase lies in
the closed outer sublevel set. -/
theorem tsupport_smoothCutoff_comp_subset {X : Type*} [TopologicalSpace X]
    {φ : X → ℝ} (hφ : Continuous φ) {a b : ℝ} (hab : a < b) :
    tsupport (fun x => smoothCutoff a b (φ x)) ⊆ {x | φ x ≤ b} := by
  apply closure_minimal ?_ (isClosed_le hφ continuous_const)
  intro x hx
  by_contra h
  exact hx (smoothCutoff_eq_zero hab (not_le.mp h).le)

/-- A universal positive constant bounds every cutoff derivative by the
reciprocal transition width, uniformly in both thresholds and the point. -/
theorem exists_pos_deriv_smoothCutoff_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, a < b → ∀ x : ℝ,
      |deriv (smoothCutoff a b) x| ≤ C / (b - a) := by
  have hd : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hc : Continuous (deriv smoothTransition) := hd.continuous_deriv (by norm_num)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hc.continuousOn
  have hb (t : ℝ) : |deriv smoothTransition t| ≤ max 1 C := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have htC : |deriv smoothTransition t| ≤ C := by
        simpa only [Real.norm_eq_abs] using hC t ht
      exact htC.trans (le_max_right _ _)
    · have hz : deriv smoothTransition t = 0 := by
        simp only [mem_Icc, not_and_or, not_le] at ht
        rcases ht with ht | ht
        · have heq : smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
            filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
            exact smoothTransition.zero_of_nonpos hs.le
          rw [heq.deriv_eq, deriv_const]
        · have heq : smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
            exact smoothTransition.one_of_one_le hs.le
          rw [heq.deriv_eq, deriv_const]
      rw [hz, abs_zero]
      exact (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro a b hab x
  have hlin := ((hasDerivAt_id x).sub_const a).div_const (b - a)
  have ht := (hd.differentiable (by norm_num) ((x - a) / (b - a))).hasDerivAt
  have hcut := (hasDerivAt_const x (1 : ℝ)).sub (ht.comp x hlin)
  have heq : deriv (smoothCutoff a b) x =
      0 - deriv smoothTransition ((x - a) / (b - a)) * (1 / (b - a)) := hcut.deriv
  rw [heq]
  simpa only [zero_sub, abs_neg, abs_mul, abs_div, abs_one,
    abs_of_pos (sub_pos.mpr hab), mul_one_div] using
    div_le_div_of_nonneg_right (hb ((x - a) / (b - a))) (sub_pos.mpr hab).le

end Real
