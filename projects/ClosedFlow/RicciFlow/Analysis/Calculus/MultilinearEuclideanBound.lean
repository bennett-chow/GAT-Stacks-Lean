/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! # A multilinear form on Euclidean space is bounded by its basis values

`norm_multilinear_le_sum_abs_single`: a continuous multilinear form on `(ℝ^d)^ι` has operator
norm at most the sum of the absolute values of its values on tuples of standard basis vectors.
-/

set_option autoImplicit false

namespace RicciFlow.Analysis.Calculus

/-- A Euclidean vector is the sum of its coordinates times the standard basis vectors. -/
theorem euclideanSpace_eq_sum_single {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    u = ∑ a, u a • EuclideanSpace.single a (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

/-- The operator norm of a continuous multilinear form on `(ℝ^d)^ι` is at most the sum of the
absolute values of its values on tuples of standard basis vectors. -/
theorem norm_multilinear_le_sum_abs_single {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : ι => EuclideanSpace ℝ (Fin d)) ℝ) :
    ‖f‖ ≤ ∑ r : ι → Fin d, |f fun i => EuclideanSpace.single (r i) (1 : ℝ)| := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun m => ?_
  have hm : f m = f fun i => ∑ a, m i a • EuclideanSpace.single a (1 : ℝ) := by
    congr 1
    funext i
    exact euclideanSpace_eq_sum_single (m i)
  rw [hm, f.map_sum]
  simp_rw [f.map_smul_univ, smul_eq_mul]
  rw [Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [abs_mul, Finset.abs_prod, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (m i) (r i)

end RicciFlow.Analysis.Calculus
