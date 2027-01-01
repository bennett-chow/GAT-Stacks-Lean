/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeLocalTrace

/-! # Interior gradient interpolation from a scalar supremum -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A smaller concentric ball needs only an arbitrary positive
multiple of the outer second jet in addition to the supremum. -/
def nativeGradientInterpolationContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : E) (r ε : ℝ), 0 < r → 0 < ε →
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (u : E → ℝ) (C M : ℝ), 0 ≤ C → 0 ≤ M →
      (∀ x ∈ Metric.ball z (3 * r), ‖u x‖ ≤ C) →
      nativeJetBound (Metric.ball z (3 * r)) M 2 u →
      nativeJetBound (Metric.ball z (2 * r)) (A * C + ε * M) 1 u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem first_difference {V : Set E} {M : ℝ} {u : E → ℝ}
    (hv : Convex ℝ V) (hm : 0 ≤ M) (hu : nativeJetBound V M 2 u)
    (x : E) (hx : x ∈ V) (y : E) (hy : y ∈ V) :
    ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ M * ‖x - y‖ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv'
  let d := fun z => fderiv ℝ u z v
  have h := hu.2 v hv'.le
  refine hv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := d)
    (fun z hz => (h.1.1 z hz).differentiableAt (by simp)) ?_ hy hx
  intro z hz
  exact ContinuousLinearMap.opNorm_le_of_unit_norm hm fun w hw => (h.2 w hw.le).2.1 z hz

private theorem short_step (z x : E) (r t : ℝ) (ht : 0 < t) (hr : t ≤ r)
    (hx : x ∈ Metric.ball z (2 * r)) (u : E → ℝ) (C M : ℝ) (hm : 0 ≤ M)
    (hb : ∀ y ∈ Metric.ball z (3 * r), ‖u y‖ ≤ C)
    (hu : nativeJetBound (Metric.ball z (3 * r)) M 2 u) :
    ‖fderiv ℝ u x‖ ≤ 2 * C / t + M * t := by
  have hs : Metric.closedBall x t ⊆ Metric.ball z (3 * r) :=
    Metric.closedBall_subset_ball' (by linarith [Metric.mem_ball.mp hx])
  have hx' := Metric.mem_closedBall_self (x := x) ht.le
  have hc := (norm_nonneg _).trans (hb x (hs hx'))
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let y := x + t • v
  have he : y - x = t • v := add_sub_cancel_left _ _
  have hh : ‖y - x‖ = t := by rw [he, norm_smul, hv, mul_one, Real.norm_of_nonneg ht.le]
  have hy : y ∈ Metric.closedBall x t := by rw [Metric.mem_closedBall, dist_eq_norm, hh]
  have hd (p : E) (hp : p ∈ Metric.closedBall x t) :
      ‖fderiv ℝ u p - fderiv ℝ u x‖ ≤ M * t := by
    have h := Metric.mem_closedBall.mp hp
    rw [dist_eq_norm] at h
    exact (first_difference (convex_ball z _) hm hu p (hs hp) x (hs hx')).trans
      (mul_le_mul_of_nonneg_left h hm)
  have h := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le' (f := u)
    (fun p hp => (hu.1.1.1 p (hs hp)).differentiableAt (by simp)) hd hx' hy
  have h₁ := norm_sub_le (u y - u x) (u y - u x - fderiv ℝ u x (y - x))
  rw [sub_sub_cancel, he, map_smul, norm_smul, Real.norm_of_nonneg ht.le] at h₁
  rw [hh, he, map_smul] at h
  have h₂ := (norm_sub_le (u y) (u x)).trans (add_le_add (hb y (hs hy)) (hb x (hs hx')))
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add, mul_div_cancel₀ _ ht.ne']
  linarith only [h₁, h₂, h]

private theorem interpolate_difference {F : Type*} [NormedAddCommGroup F]
    (s B H M : ℝ) (_hs : 0 < s) (hm : 0 ≤ M) (hh : 0 ≤ H)
    (hsmall : M * s ≤ H) (hlarge : B + B ≤ H * s)
    (x y : F) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (t : ℝ) (ht : 0 ≤ t) (h : ‖x - y‖ ≤ M * t) :
    ‖x - y‖ ≤ H * Real.sqrt t := by
  rcases le_total (Real.sqrt t) s with h₁ | h₁
  · have h₂ := (mul_le_mul_of_nonneg_left h₁ hm).trans hsmall
    have h₃ := mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg t)
    rw [mul_assoc, ← sq, Real.sq_sqrt ht] at h₃
    exact h.trans h₃
  exact (norm_sub_le x y).trans ((add_le_add hx hy).trans
    (hlarge.trans (mul_le_mul_of_nonneg_left h₁ hh)))

/-- A short difference quotient controls the gradient. For the
half Hölder bounds split pairs according to their distance. -/
theorem native_gradient_interpolation : nativeGradientInterpolationContract := by
  intro E _ _ z r ε hr he
  let s := min 1 ε
  let t := min r (ε * s / 2)
  have hs : 0 < s := by unfold s; positivity
  have ht : 0 < t := by unfold t; positivity
  have hs₁ : s ≤ 1 := min_le_left _ _
  have hs₂ : s ≤ ε := min_le_right _ _
  have ht' : t ≤ ε * s / 2 := min_le_right _ _
  obtain ⟨A, ha, hA⟩ := ((eventually_ge_atTop (2 : ℝ)).and
    (eventually_ge_atTop (4 / t / s))).exists
  have ha' : 1 ≤ A := by linarith
  refine ⟨A, ha', ?_⟩
  intro u C M hc hm hb hu
  let H := A * C + ε * M
  let B := 2 * C / t + M * t
  have hH : 0 ≤ H := by unfold H; positivity
  have h₁ : 2 * C ≤ H := by unfold H; nlinarith
  have h₂ : B + B ≤ H * s := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mp hA) hc
    have h' : 4 * C / t ≤ A * s * C := by rw [mul_div_right_comm]; exact h
    unfold B H
    simp only [div_eq_mul_inv] at h' ⊢
    linarith only [h', mul_le_mul_of_nonneg_left ht' hm]
  have h₃ : B ≤ H := by linarith [mul_le_of_le_one_right hH hs₁]
  let U := Metric.ball z (2 * r)
  have hsub : U ⊆ Metric.ball z (3 * r) := Metric.ball_subset_ball (by linarith)
  have hd (x : E) (hx : x ∈ U) : ‖fderiv ℝ u x‖ ≤ B :=
    short_step z x r t ht (min_le_left _ _) hx u C M hm hb hu
  refine ⟨⟨fun x hx => hu.1.1.1 x (hsub hx), fun x hx =>
    (hb x (hsub hx)).trans (by change C ≤ H; linarith), ?_⟩, ?_⟩
  · intro x hx y hy
    apply interpolate_difference 1 C H B one_pos (by unfold B; positivity) hH
      (by simpa using h₃) (by linarith) _ _ (hb x (hsub hx)) (hb y (hsub hy))
      _ (norm_nonneg _)
    exact (convex_ball z (2 * r)).norm_image_sub_le_of_norm_fderiv_le
      (fun p hp => (hu.1.1.1 p (hsub hp)).differentiableAt (by simp)) hd hy hx
  intro v hv
  refine ⟨fun x hx => (hu.2 v hv).1.1 x (hsub hx), ?_, ?_⟩
  · intro x hx
    simpa only [mul_one] using
      (fderiv ℝ u x).le_of_opNorm_le_of_le ((hd x hx).trans h₃) hv
  intro x hx y hy
  have h₄ : M * s ≤ H := by unfold H; nlinarith
  have h := interpolate_difference s B H M hs hm hH h₄ h₂ _ _ (hd x hx) (hd y hy)
    _ (norm_nonneg _) (first_difference (convex_ball z _) hm hu x (hsub hx) y (hsub hy))
  simpa only [sub_apply, mul_one] using
    (fderiv ℝ u x - fderiv ℝ u y).le_of_opNorm_le_of_le h hv

end DifferentialGeometry.PDE.RicciFlow
end
