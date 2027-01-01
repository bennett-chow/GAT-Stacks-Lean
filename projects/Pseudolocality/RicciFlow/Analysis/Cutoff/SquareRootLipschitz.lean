/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Square-root Lipschitz regularity from a relative derivative bound -/
noncomputable section
open Filter Set
open scoped Topology
namespace RicciFlow.Analysis.Cutoff

/-- A nonnegative differentiable scalar field with the relative bound sixteen has
an everywhere Lipschitz square root, including across its zero set. -/
theorem sqrt_two_lipschitz_of_relative_deriv {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (h0 : ∀ x, 0 ≤ f x)
    (hd : ∀ x, deriv f x ^ 2 ≤ 16 * f x) :
    LipschitzWith 2 (fun x => Real.sqrt (f x)) := by
  have hreg (ε : ℝ) (hε : 0 < ε) :
      LipschitzWith 2 (fun x => Real.sqrt (f x + ε)) := by
    have hpos (x : ℝ) : 0 < f x + ε := add_pos_of_nonneg_of_pos (h0 x) hε
    have hder (x : ℝ) : HasDerivAt (fun x => Real.sqrt (f x + ε))
        (deriv f x / (2 * Real.sqrt (f x + ε))) x := by
      exact ((hf x).hasDerivAt.add_const ε).sqrt (hpos x).ne'
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hder x).differentiableAt)
    intro x
    change ‖deriv (fun x => Real.sqrt (f x + ε)) x‖ ≤ (2 : ℝ)
    rw [(hder x).deriv, Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (hpos x)))]
    apply (div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.2 (hpos x)))).2
    have hs := Real.sq_sqrt (hpos x).le
    have ha := sq_abs (deriv f x)
    have hb := Real.sqrt_nonneg (f x + ε)
    nlinarith only [hd x, h0 x, hε, hs, ha, hb, abs_nonneg (deriv f x)]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have ht : Tendsto (fun ε : ℝ =>
      dist (Real.sqrt (f x + ε)) (Real.sqrt (f y + ε))) (𝓝[>] 0)
      (𝓝 (dist (Real.sqrt (f x)) (Real.sqrt (f y)))) := by
    have hc : Continuous (fun ε : ℝ =>
        dist (Real.sqrt (f x + ε)) (Real.sqrt (f y + ε))) := by fun_prop
    simpa only [add_zero] using
      (hc.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hreg ε hε).dist_le_mul x y

end RicciFlow.Analysis.Cutoff
