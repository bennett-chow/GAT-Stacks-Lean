/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialLogInputs
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # A smooth logarithmic defect at zero -/

noncomputable section
open scoped Matrix.Norms.Elementwise Topology ContDiff
open Filter Set Matrix DifferentialGeometry.PDE.RicciFlow

namespace MMPCheck.Projective

/-- Use analyticity only at the origin. Away from it the global
Taylor coefficient is forced by the exact identity. -/
theorem spatial_log_defect : SpatialLogDefect := by
  have ha : AnalyticAt ℝ (fun t : ℝ => 1 + t) 0 :=
    analyticAt_const.add analyticAt_id
  have hd : deriv (fun t : ℝ => Real.log (1 + t)) 0 = 1 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by norm_num)).deriv
  obtain ⟨R,hR,h⟩ := (ha.log (by norm_num)).exists_eq_sum_add_pow_mul 2
  have eq (t : ℝ) : Real.log (1 + t) = t + t ^ 2 * R t := by
    simpa [Finset.sum_range_succ, iteratedDeriv_one, hd, smul_eq_mul] using h t
  refine ⟨R, fun x hx => ⟨?_, eq x⟩⟩
  by_cases he : x = 0
  · subst x
    exact hR.contDiffAt
  have h₁ : ContDiffAt ℝ ∞ (fun t : ℝ => (Real.log (1 + t) - t) / t ^ 2) x :=
    (((contDiffAt_const.add contDiffAt_id).log hx.ne').sub contDiffAt_id).div
      (contDiffAt_id.pow 2) (pow_ne_zero _ he)
  apply h₁.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds he] with t ht
  rw [eq, add_sub_cancel_left, mul_div_cancel_left₀ _ (pow_ne_zero _ ht)]


end MMPCheck.Projective
end
