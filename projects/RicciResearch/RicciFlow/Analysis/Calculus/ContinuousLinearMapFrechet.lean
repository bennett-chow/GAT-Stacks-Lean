/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.DenseEmbedding

/-! Operator-norm differentiation verified on a dense set of input vectors.
The derivative field is controlled in operator norm, rather than merely
pointwise on individual vectors. -/

noncomputable section
open Set Filter
open scoped Topology

namespace ContinuousLinearMap

variable {E X Y S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A uniform bound on the actual derivatives on dense input vectors gives
an operator-norm Lipschitz bound on a convex parameter set. -/
theorem norm_sub_le_of_hasFDerivAt_of_denseRange
    {e : S → X} (he : DenseRange e) {A : E → X →L[ℝ] Y}
    {B : E → E →L[ℝ] X →L[ℝ] Y} {U : Set E} (hU : Convex ℝ U)
    {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ z ∈ U, ∀ v, HasFDerivAt (fun w => A w (e v)) ((B z).flip (e v)) z)
    (hb : ∀ z ∈ U, ‖B z‖ ≤ C) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖A y - A x‖ ≤ C * ‖y - x‖ := by
  apply opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _))
  intro u
  refine he.induction_on u
    (isClosed_le (A y - A x).continuous.norm (continuous_const.mul continuous_norm)) ?_
  intro v
  have hb' (z : E) (hz : z ∈ U) : ‖(B z).flip (e v)‖ ≤ C * ‖e v‖ := by
    apply ((B z).flip.le_opNorm _).trans
    rw [opNorm_flip]
    exact mul_le_mul_of_nonneg_right (hb z hz) (norm_nonneg _)
  have h := hU.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hd z hz v).hasFDerivWithinAt) hb' hx hy
  simpa only [sub_apply, mul_right_comm] using h

/-- Operator-norm continuity of the candidate derivative and its actual
pointwise realization on a dense set give the genuine Frechet derivative. -/
theorem hasFDerivAt_of_hasFDerivAt_apply_of_denseRange
    {e : S → X} (he : DenseRange e) {A : E → X →L[ℝ] Y}
    {B : E → E →L[ℝ] X →L[ℝ] Y} {x : E} (hB : ContinuousAt B x)
    (hd : ∀ᶠ z in 𝓝 x, ∀ v,
      HasFDerivAt (fun w => A w (e v)) ((B z).flip (e v)) z) :
    HasFDerivAt A (B x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hg : ∀ᶠ z in 𝓝 x, dist (B z) (B x) < ε :=
    hB.tendsto.eventually (Metric.ball_mem_nhds (B x) hε)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (hd.and hg)
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  apply opNorm_le_bound _ (mul_nonneg hε.le (norm_nonneg _))
  intro u
  refine he.induction_on u
    (isClosed_le (A y - A x - B x (y - x)).continuous.norm
      (continuous_const.mul continuous_norm)) ?_
  intro v
  have hder (z : E) (hz : z ∈ Metric.ball x δ) :
      HasFDerivWithinAt (fun w => A w (e v) - (B x).flip (e v) (w - x))
        ((B z - B x).flip (e v)) (Metric.ball x δ) z := by
    exact ((hb hz).1 v |>.sub
      (((B x).flip (e v)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).sub_const x))).hasFDerivWithinAt
  have hbound (z : E) (hz : z ∈ Metric.ball x δ) :
      ‖(B z - B x).flip (e v)‖ ≤ ε * ‖e v‖ := by
    apply ((B z - B x).flip.le_opNorm _).trans
    rw [opNorm_flip]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [dist_eq_norm] using (hb hz).2.le) (norm_nonneg _)
  have h := (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hder hbound (Metric.mem_ball_self hδ) hy
  simpa only [sub_self, map_zero, sub_zero, sub_apply, flip_apply,
    sub_right_comm, mul_right_comm] using h

/-- Local operator bounds on dense-vector derivatives imply operator-norm
continuity, without assuming it in advance. -/
theorem continuousAt_of_hasFDerivAt_apply_of_denseRange
    {e : S → X} (he : DenseRange e) {A : E → X →L[ℝ] Y}
    {B : E → E →L[ℝ] X →L[ℝ] Y} {x : E} {r C : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C)
    (hd : ∀ z ∈ Metric.ball x r, ∀ v,
      HasFDerivAt (fun w => A w (e v)) ((B z).flip (e v)) z)
    (hb : ∀ z ∈ Metric.ball x r, ‖B z‖ ≤ C) : ContinuousAt A x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min r (ε / (C + 1)), lt_min hr (div_pos hε (by linarith)), ?_⟩
  intro y hy
  have hyball : y ∈ Metric.ball x r := lt_of_lt_of_le hy (min_le_left _ _)
  have hn := norm_sub_le_of_hasFDerivAt_of_denseRange he (convex_ball x r) hC
    hd hb (Metric.mem_ball_self hr) hyball
  rw [dist_eq_norm]
  refine hn.trans_lt ?_
  have hyε : ‖y - x‖ < ε / (C + 1) := by
    rw [← dist_eq_norm]
    exact lt_of_lt_of_le hy (min_le_right _ _)
  have hprod : (C + 1) * ‖y - x‖ < ε := by
    simpa only [mul_comm] using (lt_div_iff₀ (by linarith : 0 < C + 1)).mp hyε
  nlinarith [norm_nonneg (y - x)]

end ContinuousLinearMap
