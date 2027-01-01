/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.CoordinateInvariantFrame
import RicciFlow.Analysis.ODE.SmoothParameterExistence

/-! # Uniform actual group ODE existence from coordinate frame bounds -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold Set Metric
open scoped Manifold ContDiff NNReal
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ Q] in
private theorem norm_fderiv_coordinateInvariantFrame_apply_le
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) (z : Q) (v : E) {D B : ℝ}
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hd : ‖fderiv ℝ (coordinateInvariantFrame c) z‖ ≤ D)
    (hv : ‖v‖ ≤ B) :
    ‖fderiv ℝ (fun y => coordinateInvariantFrame c y v) z‖ ≤ D * B := by
  have hdiff := (contDiff_coordinateInvariantFrame c).differentiable (by simp) z
  have he := (hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).fderiv
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hD hB)
  intro u
  have he' := congrArg (fun A : Q →L[ℝ] Q => A u) he
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add] at he'
  rw [he']
  calc _ ≤ ‖fderiv ℝ (coordinateInvariantFrame c) z‖ * ‖u‖ * ‖v‖ :=
      (fderiv ℝ (coordinateInvariantFrame c) z).le_opNorm₂ u v
    _ ≤ D * ‖u‖ * B := mul_le_mul
      (mul_le_mul_of_nonneg_right hd (norm_nonneg u)) hv (norm_nonneg v)
      (mul_nonneg hD (norm_nonneg u))
    _ = D * B * ‖u‖ := by ring

/-- A fixed velocity threshold, chosen only from the actual coordinate frame,
produces actual smooth group solutions on (-2,2) for every smooth velocity
family below that threshold. Derivatives of the velocity are not bounded.
The map is smooth on the produced time-parameter domain. -/
theorem exists_uniform_group_ode_velocity_threshold
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) (z₀ : Q) :
    ∃ δ > 0, ∀ (b : ℝ × P → E), ContDiff ℝ ∞ b → ∀ (A : Set P), IsOpen A →
      (∀ x ∈ A, ∀ t ∈ Icc (-2 : ℝ) 2, ‖b (t, x)‖ ≤ δ) →
      ∃ γ : ℝ × P → G, ContMDiffOn 𝓘(ℝ, ℝ × P) I ∞ γ (Ioo (-2 : ℝ) 2 ×ˢ A) ∧
        (∀ x ∈ A, γ (0, x) = c z₀) ∧
        (∀ x ∈ A, ∀ t ∈ Ioo (-2 : ℝ) 2,
          HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => γ (s, x)) t
            ((1 : ℝ →L[ℝ] ℝ).smulRight
              (mulInvariantVectorField (I := I) (show GroupLieAlgebra I G from b (t, x))
                (γ (t, x))))) ∧
        (∀ x ∈ A, ∀ t, c.symm (γ (t, x)) ∈ closedBall z₀ 1) := by
  obtain ⟨C, D, hC, hD⟩ := exists_coordinateInvariantFrame_bounds c z₀ 1
  let δ : ℝ := 1 / (4 * ((C : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let δn : ℝ≥0 := ⟨δ, hδ.le⟩
  refine ⟨δ, hδ, ?_⟩
  intro b hb A hA hbound
  let F : ℝ × P × Q → Q := fun q => coordinateInvariantFrame c q.2.2 (b (q.1, q.2.1))
  have hF : ContDiff ℝ ∞ F :=
    ((contDiff_coordinateInvariantFrame c).comp contDiff_snd.snd).clm_apply
      (hb.comp (contDiff_fst.prodMk contDiff_snd.fst))
  have hescape : ((C * δn : ℝ≥0) : ℝ) * 2 ≤ (1 : ℝ≥0) := by
    change (C : ℝ) * (1 / (4 * ((C : ℝ) + 1))) * 2 ≤ 1
    have hc : 0 ≤ (C : ℝ) := C.coe_nonneg
    field_simp
    nlinarith
  obtain ⟨α, hα, hinit, hode, _, hstay⟩ :=
    ParametricODE.exists_smooth_parameter_family_of_bounds F hF hA z₀ 1
      (C * δn) (D * δn) 2 (by norm_num) hescape
      (fun x hx t ht z hz => (coordinateInvariantFrame c z).le_of_opNorm_le_of_le
        (hC z hz) (hbound x hx t ht))
      (fun x hx t ht z hz => norm_fderiv_coordinateInvariantFrame_apply_le c z (b (t, x))
        D.coe_nonneg hδ.le (hD z hz) (hbound x hx t ht))
  let γ : ℝ × P → G := c ∘ α
  refine ⟨γ, c.contMDiff.comp_contMDiffOn hα.contMDiffOn, ?_, ?_, ?_⟩
  · intro x hx
    change c (α (0, x)) = c z₀
    rw [hinit x hx]
  · intro x hx t ht
    have hd := (c.contMDiff.mdifferentiableAt (by simp) (x := α (t, x))).hasMFDerivAt.comp t
      (hode x hx t ht).hasFDerivAt.hasMFDerivAt
    apply hd.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro a
    change ℝ at a
    change mfderiv 𝓘(ℝ, Q) I c (α (t, x))
      (a • coordinateInvariantFrame c (α (t, x)) (b (t, x))) =
        a • mulInvariantVectorField (I := I)
          (show GroupLieAlgebra I G from b (t, x)) (c (α (t, x)))
    rw [map_smul, mfderiv_coordinateInvariantFrame]
  · intro x hx t
    simpa only [γ, Function.comp_apply, c.symm_apply_apply, NNReal.coe_one] using hstay x hx t

end LieGroup
