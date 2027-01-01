/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.ContinuousMapDerivative
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Actual Frechet differentiation of compact continuous families

Continuous parameter families of genuine spatial derivatives define a genuine
supremum-norm derivative. The proof uses the uniform compact derivative bound
and the mean value theorem; pointwise differentiation alone is not sufficient.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `hasFDerivAt_of_hasFDerivAt_apply` from
`hasDerivAt_of_hasDerivAt_apply` in `Analysis/Calculus/ContinuousMapDerivative.lean`. Changes: the
real parameter is generalised to a parameter in a normed space (`HasFDerivAt` in place of
`HasDerivAt`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ContinuousMap
variable {P E F : Type*} [TopologicalSpace P] [CompactSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous compact family of bounded linear maps acts as a bounded
linear map into the original continuous-map space. -/
def flipLinear (f : C(P, E →L[ℝ] F)) : E →L[ℝ] C(P, F) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun p => f p v, f.continuous.clm_apply continuous_const⟩
      map_add' := fun v w => by ext p; exact map_add (f p) v w
      map_smul' := fun c v => by ext p; exact map_smul (f p) c v }
    ‖f‖ (fun v => (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (fun p => (f p).le_opNorm v |>.trans
        (mul_le_mul_of_nonneg_right (norm_coe_le_norm f p) (norm_nonneg v))))

/-- Evaluation of the actual flipped linear map is the original pointwise action. -/
theorem flipLinear_apply (f : C(P, E →L[ℝ] F)) (v : E) (p : P) :
    flipLinear f v p = f p v := rfl

/-- Flipping is itself a bounded linear operation, with norm at most one. -/
def flipLinearCLM : C(P, E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(P, F) :=
  LinearMap.mkContinuous
    { toFun := flipLinear
      map_add' := fun f g => by ext v p; rfl
      map_smul' := fun c f => by ext v p; rfl }
    1 (fun f => by
      simp only [one_mul]
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro v
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      intro p
      exact ((f p).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (norm_coe_le_norm f p) (norm_nonneg v)))

/-- Actual pointwise Frechet derivatives continuous in the compact parameter
and locally continuous in the supremum norm give the actual Banach derivative. -/
theorem hasFDerivAt_of_hasFDerivAt_apply
    {f : E → C(P, F)} {f' : E → C(P, E →L[ℝ] F)} {x : E}
    (hc : ContinuousAt f' x)
    (hd : ∀ᶠ y in 𝓝 x, ∀ p, HasFDerivAt (fun z => f z p) (f' y p) y) :
    HasFDerivAt f (flipLinear (f' x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hg : ∀ᶠ y in 𝓝 x, dist (f' y) (f' x) < ε :=
    hc.tendsto.eventually (Metric.ball_mem_nhds (f' x) hε)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (hd.and hg)
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro p
  have hder (z : E) (hz : z ∈ Metric.ball x δ) :
      HasFDerivWithinAt (fun z => f z p - f' x p (z - x))
        (f' z p - f' x p) (Metric.ball x δ) z := by
    exact ((hb hz).1 p |>.sub
      ((f' x p).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x))).hasFDerivWithinAt
  have hbound (z : E) (hz : z ∈ Metric.ball x δ) : ‖f' z p - f' x p‖ ≤ ε := by
    calc
      ‖f' z p - f' x p‖ ≤ ‖f' z - f' x‖ := norm_coe_le_norm (f' z - f' x) p
      _ ≤ ε := by simpa only [dist_eq_norm] using (hb hz).2.le
  have hh := (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hder hbound (Metric.mem_ball_self hδ) hy
  simpa only [sub_self, map_zero, sub_zero, coe_sub, Pi.sub_apply,
    flipLinear_apply, sub_right_comm] using hh

end ContinuousMap
