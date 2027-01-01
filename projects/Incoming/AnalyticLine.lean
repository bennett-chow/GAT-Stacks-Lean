/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the two moment estimates in the regular measure normalization.
-/
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.TaylorIntegral

/-! # A nonzero directional derivative of a real analytic germ

Restrict to a segment ending at a point where the function is nonzero.
The identity principle on this segment gives finite order at its start.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterate differentiation in the fixed real direction v. At a successor
the first differentiation is applied to f before the remaining steps. -/
def jetDir (n : ℕ) (v : E) (f : E → ℝ) : E → ℝ :=
  Nat.rec (motive := fun _ => (E → ℝ) → E → ℝ) (fun g => g)
    (fun _ D g => D (fun y => fderiv ℝ g y v)) n f

private theorem jetDir_line (n : ℕ) (v : E) {f : E → ℝ} {x : E} (ha : AnalyticAt ℝ f x) :
    jetDir n v f x = iteratedDeriv n (fun t : ℝ => f (x + t • v)) 0 := by
  induction n generalizing f with
  | zero =>
    rw [iteratedDeriv_zero]
    change f x = f (x + (0 : ℝ) • v)
    rw [zero_smul, add_zero]
  | succ n ih =>
    let g := fun y => fderiv ℝ f y v
    have hg : AnalyticAt ℝ g x := ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp ha.fderiv
    have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
      simpa only [zero_smul, add_zero] using hc.tendsto (0 : ℝ)
    have he : deriv (fun t : ℝ => f (x + t • v)) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => g (x + t • v)) := by
      filter_upwards [ht.eventually ha.eventually_analyticAt] with t h
      exact h.differentiableAt.deriv_comp_add_smul
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq n]
    exact ih hg

/-- A nonzero analytic germ has a nonvanishing derivative of finite
order along some real line. Order zero is allowed. -/
theorem analytic_line {f : E → ℝ} {x : E} (ha : AnalyticAt ℝ f x)
    (hn : ¬ f =ᶠ[𝓝 x] (fun _ => 0)) : ∃ (v : E) (n : ℕ), jetDir n v f x ≠ 0 := by
  obtain ⟨r, hr, hf⟩ := ha.exists_ball_analyticOnNhd
  have hpt : ∃ y ∈ Metric.ball x r, f y ≠ 0 := by
    by_contra! h
    exact hn (eventually_of_mem (Metric.ball_mem_nhds x hr) h)
  obtain ⟨y, hy, hfy⟩ := hpt
  let v := y - x
  let F := fun t : ℝ => f (x + t • v)
  have hv : ‖v‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hy
  have hF : AnalyticOnNhd ℝ F (Icc 0 1) := by
    intro t ht
    have hm : x + t • v ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv
    have hl : AnalyticAt ℝ (fun s : ℝ => x + s • v) t := by fun_prop
    exact (hf _ hm).comp_of_eq hl rfl
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hfin : analyticOrderAt F 0 ≠ ⊤ := by
    intro h
    have hz := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc h₀
      (analyticOrderAt_eq_top.mp h)
    have h1 : F 1 = 0 := hz (right_mem_Icc.mpr zero_le_one)
    apply hfy
    simpa only [F, v, one_smul, add_sub_cancel] using h1
  refine ⟨v, analyticOrderNatAt F 0, ?_⟩
  rw [jetDir_line _ _ ha]
  exact ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hF 0 h₀)).mp
    (Nat.cast_analyticOrderNatAt hfin).symm).2

end MMPCheck
end
