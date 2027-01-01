/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Applying strongly convergent uniformly bounded operators

Uniform operator bounds allow the input vector to vary along a convergent
family. In particular, powers preserve strong convergence.
-/

open Filter
open scoped Topology
namespace ContinuousLinearMap
variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
  {l : Filter ι}

/-- Uniformly bounded strongly convergent operators act continuously on varying vectors. -/
theorem tendsto_apply_of_uniform_bound
    (A : ι → E →L[𝕜] F) (T : E →L[𝕜] F) (C : ℝ)
    (hbound : ∀ i, ‖A i‖ ≤ C) (hA : ∀ x, Tendsto (fun i => A i x) l (𝓝 (T x)))
    {v : ι → E} {x : E} (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun i => A i (v i)) l (𝓝 (T x)) := by
  have hsmall : Tendsto (fun i => A i (v i - x)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun i => (A i).le_of_opNorm_le (hbound i) _)
    simpa only [sub_self, norm_zero, mul_zero] using
      (hv.sub (tendsto_const_nhds : Tendsto (fun _ : ι => x) l (𝓝 x))).norm.const_mul C
  convert hsmall.add (hA x) using 1 <;> simp only [map_sub, sub_add_cancel, zero_add]

/-- Every fixed power preserves uniformly bounded strong operator convergence. -/
theorem tendsto_pow_apply_of_uniform_bound
    (A : ι → E →L[𝕜] E) (T : E →L[𝕜] E) (C : ℝ)
    (hbound : ∀ i, ‖A i‖ ≤ C) (hA : ∀ x, Tendsto (fun i => A i x) l (𝓝 (T x)))
    (k : ℕ) (x : E) : Tendsto (fun i => (A i ^ k) x) l (𝓝 ((T ^ k) x)) := by
  induction k with
  | zero =>
    change Tendsto (fun _ : ι => x) l (𝓝 x)
    exact tendsto_const_nhds
  | succ k ih =>
    simpa only [pow_succ', mul_apply_eq_comp] using
      tendsto_apply_of_uniform_bound A T C hbound hA ih
end ContinuousLinearMap
