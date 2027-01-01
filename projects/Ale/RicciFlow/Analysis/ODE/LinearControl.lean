/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.SmoothParameterExistence
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Uniform ODE existence for a smooth frame and small controls

The velocity threshold is chosen from an actual smooth operator field and a
fixed state ball, before the control family. Only the control values are
bounded; its parameter derivatives may be arbitrarily large.
-/

noncomputable section
open Set Metric
open scoped ContDiff NNReal
namespace ParametricODE
variable {P Q V : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
private theorem norm_fderiv_frame_apply_le (A : Q → V →L[ℝ] Q)
    (hA : ContDiff ℝ ∞ A) (z : Q) (v : V) {D B : ℝ}
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hd : ‖fderiv ℝ A z‖ ≤ D) (hv : ‖v‖ ≤ B) :
    ‖fderiv ℝ (fun y => A y v) z‖ ≤ D * B := by
  have he := ((hA.differentiable (by simp) z).hasFDerivAt.clm_apply
    (hasFDerivAt_const v z)).fderiv
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hD hB)
  intro u
  have he' := congrArg (fun T : Q →L[ℝ] Q => T u) he
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add] at he'
  rw [he']
  calc _ ≤ ‖fderiv ℝ A z‖ * ‖u‖ * ‖v‖ := (fderiv ℝ A z).le_opNorm₂ u v
    _ ≤ D * ‖u‖ * B := mul_le_mul
      (mul_le_mul_of_nonneg_right hd (norm_nonneg u)) hv (norm_nonneg v)
      (mul_nonneg hD (norm_nonneg u))
    _ = D * B * ‖u‖ := by ring

/-- For every fixed state ball, a threshold depending only on the actual
smooth frame gives jointly smooth solutions for every sufficiently small
control family. The actual solutions stay in the fixed ball. -/
theorem exists_uniform_linear_control_threshold
    (A : Q → V →L[ℝ] Q) (hA : ContDiff ℝ ∞ A) (z₀ : Q) {R : ℝ} (hR : 0 < R) :
    ∃ δ > 0, ∀ (b : ℝ × P → V), ContDiff ℝ ∞ b → ∀ (U : Set P), IsOpen U →
      (∀ x ∈ U, ∀ t ∈ Icc (-2 : ℝ) 2, ‖b (t, x)‖ ≤ δ) →
      ∃ γ : ℝ × P → Q, ContDiffOn ℝ ∞ γ (Ioo (-2 : ℝ) 2 ×ˢ U) ∧
        (∀ x ∈ U, γ (0, x) = z₀) ∧
        (∀ x ∈ U, ∀ t ∈ Ioo (-2 : ℝ) 2,
          HasDerivAt (fun s => γ (s, x)) (A (γ (t, x)) (b (t, x))) t) ∧
        (∀ x ∈ U, ∀ t, γ (t, x) ∈ closedBall z₀ R) := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn
    hA.continuous.continuousOn
  obtain ⟨D₀, hD₀⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn
    (hA.continuous_fderiv (by simp)).continuousOn
  let C : ℝ≥0 := ⟨max C₀ 0, le_max_right _ _⟩
  let D : ℝ≥0 := ⟨max D₀ 0, le_max_right _ _⟩
  have hC (z : Q) (hz : z ∈ closedBall z₀ R) : ‖A z‖ ≤ C :=
    (hC₀ z hz).trans (le_max_left _ _)
  have hD (z : Q) (hz : z ∈ closedBall z₀ R) : ‖fderiv ℝ A z‖ ≤ D :=
    (hD₀ z hz).trans (le_max_left _ _)
  let δ : ℝ := R / (4 * ((C : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let δn : ℝ≥0 := ⟨δ, hδ.le⟩
  let Rn : ℝ≥0 := ⟨R, hR.le⟩
  refine ⟨δ, hδ, ?_⟩
  intro b hb U hU hbound
  let F : ℝ × P × Q → Q := fun q => A q.2.2 (b (q.1, q.2.1))
  have hF : ContDiff ℝ ∞ F :=
    (hA.comp contDiff_snd.snd).clm_apply
      (hb.comp (contDiff_fst.prodMk contDiff_snd.fst))
  have hescape : ((C * δn : ℝ≥0) : ℝ) * 2 ≤ Rn := by
    change (C : ℝ) * (R / (4 * ((C : ℝ) + 1))) * 2 ≤ R
    have hc : 0 ≤ (C : ℝ) := C.coe_nonneg
    field_simp
    nlinarith
  obtain ⟨γ, hγ, hi, hd, _, hs⟩ := exists_smooth_parameter_family_of_bounds
    F hF hU z₀ Rn (C * δn) (D * δn) 2 (by norm_num) hescape
    (fun x hx t ht z hz => (A z).le_of_opNorm_le_of_le (hC z hz) (hbound x hx t ht))
    (fun x hx t ht z hz => norm_fderiv_frame_apply_le A hA z (b (t, x))
      D.coe_nonneg hδ.le (hD z hz) (hbound x hx t ht))
  exact ⟨γ, hγ, hi, hd, hs⟩

end ParametricODE
