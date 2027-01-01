/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.LinearControl
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Uniform radial solutions in an actual local coframe

An inverse frame on a fixed state ball suffices. Neither a Lie group nor an
extension of the inverse identities outside that ball is required.
-/

noncomputable section
open Set Metric
open scoped ContDiff
namespace LocalCoframe
variable {P Q E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A fixed local inverse frame produces radial solutions for every bounded
smooth coefficient form on a single common source ball. Both the actual ODE
and the actual coframe time component are retained. -/
theorem exists_uniform_radial_solution
    (theta : Q → Q →L[ℝ] E) (A : Q → E →L[ℝ] Q) (hA : ContDiff ℝ ∞ A)
    (z₀ : Q) {ρ : ℝ} (hρ : 0 < ρ)
    (hinverse : ∀ z ∈ closedBall z₀ ρ,
      (theta z).comp (A z) = ContinuousLinearMap.id ℝ E)
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) :
    ∃ r > 0, 2 * r ≤ R ∧ ∀ (omega : P → P →L[ℝ] E), ContDiff ℝ ∞ omega →
      (∀ y ∈ ball (0 : P) R, ‖omega y‖ ≤ M) →
      ∃ γ : ℝ × P → Q,
        ContDiffOn ℝ ∞ γ (Ioo (-2 : ℝ) 2 ×ˢ ball (0 : P) r) ∧
        (∀ x ∈ ball (0 : P) r, γ (0, x) = z₀) ∧
        (∀ x ∈ ball (0 : P) r, ∀ t ∈ Ioo (-2 : ℝ) 2,
          HasDerivAt (fun s => γ (s, x)) (A (γ (t, x)) (omega (t • x) x)) t) ∧
        (∀ x ∈ ball (0 : P) r, ∀ t ∈ Ioo (-2 : ℝ) 2,
          theta (γ (t, x)) (fderiv ℝ γ (t, x) (1, 0)) = omega (t • x) x) ∧
        (∀ x ∈ ball (0 : P) r, ∀ t, γ (t, x) ∈ closedBall z₀ ρ) := by
  obtain ⟨δ, hδ, hsolve⟩ := ParametricODE.exists_uniform_linear_control_threshold
    (P := P) A hA z₀ hρ
  let r := min (R / 4) (δ / (2 * (M + 1)))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrR : 4 * r ≤ R := by
    have h := min_le_left (R / 4) (δ / (2 * (M + 1)))
    dsimp [r]
    linarith
  have hrδ : 2 * (M + 1) * r ≤ δ := by
    have h := (le_div_iff₀ (show 0 < 2 * (M + 1) by positivity)).mp
      (min_le_right (R / 4) (δ / (2 * (M + 1))))
    dsimp [r]
    nlinarith [h]
  refine ⟨r, hr, by linarith, ?_⟩
  intro omega homega hbound
  let b : ℝ × P → E := fun q => omega (q.1 • q.2) q.2
  have hb : ContDiff ℝ ∞ b :=
    (homega.comp (contDiff_fst.smul contDiff_snd)).clm_apply contDiff_snd
  have hbnd (x : P) (hx : x ∈ ball (0 : P) r) (t : ℝ)
      (ht : t ∈ Icc (-2 : ℝ) 2) : ‖b (t, x)‖ ≤ δ := by
    have hxnorm : ‖x‖ < r := by simpa only [mem_ball, dist_zero_right] using hx
    have htx : t • x ∈ ball (0 : P) R := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
      calc |t| * ‖x‖ ≤ 2 * ‖x‖ := mul_le_mul_of_nonneg_right (abs_le.mpr ht) (norm_nonneg x)
        _ < 2 * r := by linarith
        _ ≤ R := by linarith
    calc ‖b (t, x)‖ ≤ ‖omega (t • x)‖ * ‖x‖ := (omega (t • x)).le_opNorm x
      _ ≤ M * r := mul_le_mul (hbound _ htx) hxnorm.le (norm_nonneg x) hM
      _ ≤ δ := by nlinarith
  obtain ⟨γ, hγ, hi, hd, hs⟩ := hsolve b hb (ball (0 : P) r) isOpen_ball hbnd
  refine ⟨γ, hγ, hi, hd, ?_, hs⟩
  intro x hx t ht
  have hg : DifferentiableAt ℝ γ (t, x) :=
    (hγ.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ht, hx⟩)).differentiableAt
      (by simp)
  have htime := hg.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  rw [htime.unique (hd x hx t ht)]
  exact congrArg (fun T : E →L[ℝ] E => T (omega (t • x) x))
    (hinverse _ (hs x hx t))

end LocalCoframe
