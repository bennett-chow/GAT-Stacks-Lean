import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-! Smooth extension of a rapidly rotating vector multiplied by a flat factor. -/

noncomputable section
open scoped ContDiff
open Polynomial Real Filter Topology
namespace IndexTheory.AngularLimit

private def weight (p : ℝ[X]) (s : ℝ) := p.eval s⁻¹ * expNegInvGlue s

private def turn (p : ℝ[X]) (φ : ℝ → ℝ) := fun x : ℝ × ℝ =>
  weight p x.1 * φ (x.2 * x.1⁻¹)

private def nextWeight (p : ℝ[X]) := X ^ 2 * (p - derivative p)

private theorem weight_deriv (p : ℝ[X]) (s : ℝ) :
    HasDerivAt (weight p) (weight (nextWeight p) s) s :=
  expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p s

private theorem turn_zero (p : ℝ[X]) {φ : ℝ → ℝ} (hb : ∀ t, |φ t| ≤ 1)
    (x : ℝ × ℝ) (h : x.1 = 0) :
    HasFDerivAt (turn p φ) (0 : (ℝ × ℝ) →L[ℝ] ℝ) x := by
  have hf : HasFDerivAt (fun y : ℝ × ℝ => weight p y.1) (0 : ℝ × ℝ →L[ℝ] ℝ) x := by
    have hh := (weight_deriv p x.1).comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ))
    simpa [weight, h, Function.comp_def] using hh
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hf ⊢
  intro ε hε
  filter_upwards [hf hε] with y hy
  simp only [turn, h, zero_apply, show weight p 0 = 0 by simp [weight],
    zero_mul, sub_zero, norm_mul, Real.norm_eq_abs] at hy ⊢
  exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans hy

private theorem turn_hasFDerivAt (p : ℝ[X]) {φ ψ : ℝ → ℝ} (hb : ∀ t, |φ t| ≤ 1)
    (hd : ∀ t, HasDerivAt φ (ψ t) t) (x : ℝ × ℝ) :
    HasFDerivAt (turn p φ)
      ((turn (nextWeight p) φ x - x.2 * turn (X^2 * p) ψ x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       turn (X * p) ψ x • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  by_cases h : x.1 = 0
  · simpa [turn, weight, h] using turn_zero p hb x h
  have ha := hasFDerivAt_fst (p := x) (𝕜 := ℝ)
  have hv := hasFDerivAt_snd (p := x) (𝕜 := ℝ)
  have hc := (hd (x.2 * x.1⁻¹)).comp_hasFDerivAt x
    (hv.mul ((hasDerivAt_inv h).comp_hasFDerivAt x ha))
  have hg := ((weight_deriv p x.1).comp_hasFDerivAt x ha).mul hc
  convert! hg using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [turn, weight, Function.comp_def, inv_pow]
  ring

private theorem turn_succ (n : ℕ) {φ ψ : ℝ → ℝ} (hb : ∀ t, |φ t| ≤ 1)
    (hd : ∀ t, HasDerivAt φ (ψ t) t)
    (hu : ∀ p, ContDiff ℝ n (turn p φ))
    (hv : ∀ p, ContDiff ℝ n (turn p ψ)) (p : ℝ[X]) :
    ContDiff ℝ (↑n + 1) (turn p φ) := by
  refine contDiff_succ_iff_fderiv_apply.mpr
    ⟨fun x => (turn_hasFDerivAt p hb hd x).differentiableAt, by simp, fun y => ?_⟩
  simp_rw [(turn_hasFDerivAt p hb hd _).fderiv, add_apply,
    smul_apply, smul_eq_mul]
  exact ((hu _).sub (contDiff_snd.mul (hv _)) |>.mul contDiff_const).add
    ((hv _).mul contDiff_const)

private theorem turn_smooth (n : ℕ) :
    (∀ p, ContDiff ℝ n (turn p sin)) ∧ (∀ p, ContDiff ℝ n (turn p cos)) := by
  induction n with
  | zero =>
    constructor
    · intro p
      exact contDiff_zero.mpr (show Differentiable ℝ (turn p sin) from fun x =>
        (turn_hasFDerivAt p abs_sin_le_one hasDerivAt_sin x).differentiableAt).continuous
    · intro p
      exact contDiff_zero.mpr (show Differentiable ℝ (turn p cos) from fun x =>
        (turn_hasFDerivAt p abs_cos_le_one hasDerivAt_cos x).differentiableAt).continuous
  | succ n ih =>
    refine ⟨turn_succ n abs_sin_le_one hasDerivAt_sin ih.1 ih.2,
      turn_succ n abs_cos_le_one (ψ := fun t => -sin t) hasDerivAt_cos ih.2 ?_⟩
    intro p
    convert! (ih.1 p).neg using 1
    funext x
    simp [turn]

/-- Both components extend smoothly even with arbitrarily many turns near the zero set. -/
theorem smooth_flat_turn :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => expNegInvGlue x.1 * cos (x.2 / x.1)) ∧
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => expNegInvGlue x.1 * sin (x.2 / x.1)) := by
  constructor
  · exact contDiff_infty.mpr fun n => by
      convert! (turn_smooth n).2 1 using 1
      funext x
      simp [turn, weight, div_eq_mul_inv]
  · exact contDiff_infty.mpr fun n => by
      convert! (turn_smooth n).1 1 using 1
      funext x
      simp [turn, weight, div_eq_mul_inv]

end IndexTheory.AngularLimit
