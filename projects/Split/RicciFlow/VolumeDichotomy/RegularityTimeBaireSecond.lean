/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The centered second quotient recovers the genuine second derivative -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- A smooth scalar slice has its true second derivative as the limit of
centered second differences along the fixed sequence 1/(n+1). -/
theorem tendsto_centered_second_difference
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Tendsto (fun n : ℕ =>
      (f (1/((n:ℝ)+1))-2*f 0+f (-(1/((n:ℝ)+1)))) / (1/((n:ℝ)+1))^2)
      atTop (𝓝 (deriv (deriv f) 0)) := by
  let d : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdn (n : ℕ) : d n ≠ 0 := ne_of_gt (by dsimp only [d]; positivity)
  have hpoly (h : ℝ) : taylorWithinEval f 2 univ 0 h =
      f 0 + h*deriv f 0 + h^2/2*deriv (deriv f) 0 := by
    rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0, taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_univ, iteratedDeriv_succ, iteratedDeriv_zero,
      smul_eq_mul]
    ring_nf
    simp
  have hTaylor : Tendsto (fun h => (f h-taylorWithinEval f 2 univ 0 h)/h^2)
      (𝓝 0) (𝓝 0) := by
    simpa only [nhdsWithin_univ, sub_zero] using
      Real.taylor_tendsto (n := 2) convex_univ (mem_univ 0) hf.contDiffOn
  have hneg : Tendsto (fun n => -d n) atTop (𝓝 0) := by
    simpa only [neg_zero] using hd.neg
  have hlim := ((hTaylor.comp hd).add (hTaylor.comp hneg)).add_const
    (deriv (deriv f) 0)
  simp only [zero_add] at hlim
  convert hlim using 1
  funext n
  change (f (d n)-2*f 0+f (-d n))/(d n)^2 =
    (f (d n)-taylorWithinEval f 2 univ 0 (d n))/(d n)^2 +
      (f (-d n)-taylorWithinEval f 2 univ 0 (-d n))/(-d n)^2 + deriv (deriv f) 0
  rw [hpoly, hpoly]
  field_simp [hdn n]
  ring

end RicciFlow.VolumeDichotomy
