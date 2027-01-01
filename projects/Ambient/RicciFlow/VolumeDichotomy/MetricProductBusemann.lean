/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The exact Busemann limit of an actual metric product line -/
noncomputable section
open Filter
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- An exact Pythagorean distance identity determines the Busemann limit.
No smoothness, curvature or time regularity is used. -/
theorem tendsto_distance_sub_nat_of_pythagorean (d : ℕ → ℝ) (A z : ℝ)
    (hd : ∀ n, 0 ≤ d n)
    (hpyth : ∀ n, d n ^ 2 = A ^ 2 + ((n : ℝ) - z) ^ 2) :
    Tendsto (fun n => d n - (n : ℝ)) atTop (𝓝 (-z)) := by
  have hlower : Tendsto (fun n : ℕ => (n : ℝ) - z) atTop atTop :=
    tendsto_atTop.2 fun B => by
      filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ))
        atTop atTop).eventually_ge_atTop (B + z)] with n hn
      linarith
  have hden : Tendsto (fun n : ℕ => d n + (n : ℝ) - z) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [hd n]) hlower
  have hdiv : Tendsto (fun n : ℕ => A ^ 2 / (d n + (n : ℝ) - z)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hsame : (fun n : ℕ => d n - (n : ℝ)) =ᶠ[atTop]
      (fun n => A ^ 2 / (d n + (n : ℝ) - z) - z) := by
    filter_upwards [hden.eventually_gt_atTop 0] with n hn
    apply eq_sub_iff_add_eq.mpr
    apply (eq_div_iff (ne_of_gt hn)).mpr
    nlinarith [hpyth n]
  simpa using (hdiv.sub_const z).congr' hsame.symm

/-- The actual product metric has the exact squared-distance law used above. -/
theorem withLp_prod_dist_sq {Y : Type*} [MetricSpace Y]
    (p q : WithLp 2 (Y × ℝ)) :
    dist p q ^ 2 = dist p.ofLp.1 q.ofLp.1 ^ 2 + dist p.ofLp.2 q.ofLp.2 ^ 2 := by
  rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two]
  have hn : 0 ≤ dist p.ofLp.1 q.ofLp.1 ^ 2 + dist p.ofLp.2 q.ofLp.2 ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  simpa only [one_div,WithLp.fst,WithLp.snd,Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow hn (by decide : (2 : ℕ) ≠ 0)
end RicciFlow.VolumeDichotomy
