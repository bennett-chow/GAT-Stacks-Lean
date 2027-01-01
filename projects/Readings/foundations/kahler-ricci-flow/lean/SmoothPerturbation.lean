/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum

/-! # A smooth perturbation with prescribed linear part

The equation is p = V q + R p, where V is bounded linear, R vanishes at zero
and its derivative at zero vanishes. Only the solution space must be complete.
All hypotheses on R are local. The book supplies the geometric and parabolic
arguments needed to apply this result to a change of initial potential.
-/

open Filter
open scoped Topology ContDiff

namespace RicciFlow.Analysis.SmoothPerturbation

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The smooth branch near zero, its linearization, and uniqueness in one
neighborhood of zero in the solution space, independent of the parameter. -/
-- BEGIN READER smooth_branch
theorem smooth_branch [CompleteSpace Z] (V : E →L[ℝ] Z) (R : Z → Z)
    (hzero : R 0 = 0) (hder : HasFDerivAt R (0 : Z →L[ℝ] Z) 0)
    (hs : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ R z) :
    ∃ p : E → Z, p 0 = 0 ∧ HasFDerivAt p V 0 ∧
      (∀ᶠ q in 𝓝 0, p q = V q + R (p q) ∧ ContDiffAt ℝ ∞ p q) ∧
      (∀ᶠ z in 𝓝 0, ∀ q, z = V q + R z → z = p q) := by
  let G : Z → Z := fun z => z - R z
  let I := ContinuousLinearEquiv.refl ℝ Z
  have hG : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ G z := by
    filter_upwards [hs] with z hz
    exact contDiffAt_id.sub hz
  have hG₀ : G 0 = 0 := by simp [G, hzero]
  have hD : HasFDerivAt G (I : Z →L[ℝ] Z) 0 := by
    simpa [I, G] using I.toContinuousLinearMap.hasFDerivAt.fun_sub hder
  have hG' := hG.self_of_nhds
  let e := hG'.toOpenPartialHomeomorph G hD (by simp)
  have hsource : (0 : Z) ∈ e.source := hG'.mem_toOpenPartialHomeomorph_source hD (by simp)
  have htarget : (0 : Z) ∈ e.target := hG₀ ▸ e.map_source hsource
  have he : e.symm 0 = 0 := by
    calc
      e.symm 0 = e.symm (e 0) := congrArg e.symm hG₀.symm
      _ = 0 := e.left_inv hsource
  have hi : (fderiv ℝ G 0).IsInvertible := ⟨I, hD.fderiv.symm⟩
  have hinv : ∀ᶠ z in 𝓝 0, (fderiv ℝ G z).IsInvertible :=
    (hG'.continuousAt_fderiv (by simp)).eventually hi.eventually_nhds
  have hnear : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ e.symm y := by
    have hlim : Tendsto e.symm (𝓝 0) (𝓝 0) := by
      simpa only [he] using (e.symm.continuousAt htarget).tendsto
    filter_upwards [e.open_target.mem_nhds htarget, hlim.eventually hinv,
      hlim.eventually hG] with y hy hyi hys
    obtain ⟨B, hB⟩ := hyi
    have hdy : HasFDerivAt G (B : Z →L[ℝ] Z) (e.symm y) := by
      rw [hB]
      exact (hys.differentiableAt (by simp)).hasFDerivAt
    exact e.contDiffAt_symm hy hdy hys
  refine ⟨e.symm ∘ V, by simpa using he, ?_, ?_, ?_⟩
  · have hinv₀ := e.hasFDerivAt_symm (f' := I) htarget
      (show HasFDerivAt G (I : Z →L[ℝ] Z) (e.symm 0) by rwa [he])
    have h0 : HasFDerivAt e.symm (I.symm : Z →L[ℝ] Z) (V 0) := by rwa [map_zero]
    exact h0.comp 0 V.hasFDerivAt
  · have hv : Tendsto V (𝓝 0) (𝓝 0) := by simpa using V.continuous.tendsto 0
    filter_upwards [hv.eventually (e.open_target.eventually_mem htarget),
      hv.eventually hnear] with q hq hq'
    exact ⟨sub_eq_iff_eq_add.mp (show e.symm (V q) - R (e.symm (V q)) = V q from
      e.right_inv hq), hq'.comp q V.contDiff.contDiffAt⟩
  · filter_upwards [e.open_source.mem_nhds hsource] with z hz q heq
    have hm : e z = V q := sub_eq_iff_eq_add.mpr heq
    exact (e.left_inv hz).symm.trans (congrArg e.symm hm)
-- END READER smooth_branch

/-- A continuous second derivative at the base point gives a quadratic bound
for the first-order error on one neighborhood, uniformly over directions. -/
-- BEGIN READER quadratic_error
theorem quadratic_error (p : E → Z) (V : E →L[ℝ] Z) (hp : p 0 = 0)
    (hd : HasFDerivAt p V 0) (h₂ : ContDiffAt ℝ 2 p 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in 𝓝 0, ‖p q - V q‖ ≤ C * ‖q‖ ^ 2 := by
  obtain ⟨K, U, hU, hLip⟩ :=
    (h₂.fderiv_right (m := 1) (le_of_eq (by norm_num))).exists_lipschitzOnWith
  have hdiff : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℝ p x :=
    (h₂.eventually (by simp)).mono fun _ hx => hx.differentiableAt (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hdiff)
  refine ⟨(K : ℝ) + 1, add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with q hq
  have hsub : Metric.closedBall (0 : E) ‖q‖ ⊆
      U ∩ {x | DifferentiableAt ℝ p x} := by
    apply Set.Subset.trans _ hball
    exact Metric.closedBall_subset_ball (by simpa [Metric.mem_ball] using hq)
  have bound : ∀ x ∈ Metric.closedBall (0 : E) ‖q‖,
      ‖fderiv ℝ p x - V‖ ≤ ((K : ℝ) + 1) * ‖q‖ := by
    intro x hx
    have hx' : ‖x‖ ≤ ‖q‖ := by simpa [Metric.mem_closedBall] using hx
    have hxK := hLip.dist_le_mul x (hsub hx).1 0 (mem_of_mem_nhds hU)
    rw [hd.fderiv, dist_eq_norm, dist_zero_right] at hxK
    exact hxK.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hx'
      (norm_nonneg _) (add_nonneg K.coe_nonneg zero_le_one))
  have h := (convex_closedBall (0 : E) ‖q‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun _ h => (hsub h).2) bound (Metric.mem_closedBall_self (norm_nonneg _))
    (show q ∈ Metric.closedBall (0 : E) ‖q‖ by simp [Metric.mem_closedBall])
  simpa [hp, pow_two, mul_assoc] using h
-- END READER quadratic_error

/-- Combine the two conclusions for a bounded source solver H and a smooth
nonlinear source N with zero value and zero derivative at the origin. -/
-- BEGIN READER solution_estimate
theorem solution_estimate [CompleteSpace Z] {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (V : E →L[ℝ] Z) (H : Y →L[ℝ] Z) (N : Z → Y)
    (hzero : N 0 = 0) (hder : HasFDerivAt N (0 : Z →L[ℝ] Y) 0)
    (hs : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ N z) :
    ∃ (p : E → Z) (C : ℝ), 0 < C ∧ p 0 = 0 ∧ HasFDerivAt p V 0 ∧
      (∀ᶠ q in 𝓝 0, p q = V q + H (N (p q)) ∧ ContDiffAt ℝ ∞ p q ∧
        ‖p q - V q‖ ≤ C * ‖q‖ ^ 2) ∧
      (∀ᶠ z in 𝓝 0, ∀ q, z = V q + H (N z) → z = p q) := by
  have hD : HasFDerivAt (H ∘ N) (0 : Z →L[ℝ] Z) 0 := by
    simpa using (H.hasFDerivAt (x := N 0)).comp 0 hder
  have hS : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (H ∘ N) z := by
    filter_upwards [hs] with z hz
    exact H.contDiff.contDiffAt.comp z hz
  obtain ⟨p, hp, hd, hsol, huniq⟩ :=
    smooth_branch V (H ∘ N) (by simp [hzero]) hD hS
  have ht : ContDiffAt ℝ 2 p 0 := hsol.self_of_nhds.2.of_le (by simp)
  obtain ⟨C, hC, hquad⟩ := quadratic_error p V hp hd ht
  refine ⟨p, C, hC, hp, hd, ?_, huniq⟩
  filter_upwards [hsol, hquad] with q hq hq'
  exact ⟨hq.1, hq.2, hq'⟩
-- END READER solution_estimate


end RicciFlow.Analysis.SmoothPerturbation
