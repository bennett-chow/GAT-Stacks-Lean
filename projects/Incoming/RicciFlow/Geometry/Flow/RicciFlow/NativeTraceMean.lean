/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import RicciFlow.Geometry.Flow.RicciFlow.NativeAffineHessian

/-! # Quantitative chart means from lower trace bounds -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Real trace on a complex line with no normalization of its direction. -/
def nativeLowerLineTrace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℝ) (p : E) (L : ℝ) : Prop :=
  ContDiffAt ℝ 2 f p ∧ ∀ v : E,
    -L * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) p v v +
      fderiv ℝ (fderiv ℝ f) p (Complex.I • v) (Complex.I • v)

/-- A loss quadratic in the radius, uniform over functions satisfying
the same trace bound and valid with arbitrary Haar normalization. -/
def nativeTraceMeanContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (f : E → ℝ) (y : E) (s L : ℝ), 0 < s → 0 ≤ L →
    ContinuousOn f (Metric.closedBall y s) →
    (∀ p ∈ Metric.ball y s, nativeLowerLineTrace f p L) →
    ρ.real (Metric.ball y s) * (f y - (L + 1) * s ^ 2) ≤
      ∫ x in Metric.ball y s, f x ∂ρ

open Metric

private theorem square_trace_shift {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (y p : X) :
    let q := fun x : X => ‖x - y‖ ^ 2
    ContDiffAt ℝ 2 q p ∧ ∀ v, fderiv ℝ (fderiv ℝ q) p v v = 2 * ‖v‖ ^ 2 := by
  have he : (fun x : X => ‖x - y‖ ^ 2) =
      (fun x => ‖-y + ContinuousLinearMap.id ℝ X x‖ ^ 2) := by
    ext x
    simp [sub_eq_neg_add]
  rw [he]
  obtain ⟨hc, hh⟩ := native_affine_hessian (fun x : X => ‖x‖ ^ 2) (-y)
    (ContinuousLinearMap.id ℝ X) p (contDiff_norm_sq ℝ).contDiffAt
  refine ⟨hc, fun v => ?_⟩
  rw [hh, fderiv_norm_sq]
  rw [two_smul, fderiv_add (innerSL ℝ (E := X)).differentiableAt
    (innerSL ℝ (E := X)).differentiableAt]
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.fderiv, add_apply, two_mul]
  exact congrArg₂ (· + ·) (real_inner_self_eq_norm_sq v) (real_inner_self_eq_norm_sq v)

private theorem square_trace_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f q : X → ℝ} {p : X} (hf : ContDiffAt ℝ 2 f p) (hq : ContDiffAt ℝ 2 q p) (a : ℝ) :
    fderiv ℝ (fderiv ℝ (f + a • q)) p =
      fderiv ℝ (fderiv ℝ f) p + a • fderiv ℝ (fderiv ℝ q) p := by
  have he : fderiv ℝ (f + a • q) =ᶠ[𝓝 p] fderiv ℝ f + a • fderiv ℝ q := by
    filter_upwards [hf.eventually (by simp), hq.eventually (by simp)] with x h k
    exact ((h.differentiableAt (by norm_num)).hasFDerivAt.add
      ((k.differentiableAt (by norm_num)).hasFDerivAt.const_smul a)).fderiv
  rw [he.fderiv_eq]
  exact (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.add
    (((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.const_smul a)).fderiv

/-- The square adds four times its coefficient to the line
trace. Its integral costs at most the coefficient times s²
times the volume of the same ball. -/
theorem native_trace_mean_of_strict.{u} (hstrict :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
      (f : E → ℝ) (y : E) (s : ℝ), 0 < s → ContinuousOn f (Metric.closedBall y s) →
      (∀ p ∈ Metric.ball y s, ContDiffAt ℝ 2 f p ∧ ∀ v : E, v ≠ 0 →
        0 < fderiv ℝ (fderiv ℝ f) p v v +
          fderiv ℝ (fderiv ℝ f) p (Complex.I • v) (Complex.I • v)) →
      ρ.real (Metric.ball y s) * f y ≤ ∫ x in Metric.ball y s, f x ∂ρ) :
    nativeTraceMeanContract.{u} := by
  intro E _ _ _ _ _ ρ _ f y s L hs hL hc ht
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let q := fun x : E => ‖x - y‖ ^ 2
  let F := f + (L + 1) • q
  have hq : Continuous q := by unfold q; fun_prop
  have hF : ContinuousOn F (closedBall y s) := hc.add (hq.continuousOn.const_smul _)
  have hb : ρ.real (ball y s) * F y ≤ ∫ x in ball y s, F x ∂ρ := by
    apply hstrict ρ F y s hs hF
    intro p hp
    obtain ⟨hf, hh⟩ := ht p hp
    obtain ⟨hd, hd'⟩ := square_trace_shift y p
    refine ⟨hf.add (hd.const_smul (L + 1)), fun v hv => ?_⟩
    unfold F q
    rw [square_trace_add hf hd]
    simp only [add_apply, smul_apply, smul_eq_mul, hd', norm_smul, Complex.norm_I, one_mul]
    have hv' : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    linarith only [hh v, hv', mul_nonneg hL hv'.le]
  have hy : F y = f y := by simp [F, q]
  rw [hy] at hb
  let D := (L + 1) * s ^ 2
  have hi : IntegrableOn f (ball y s) ρ :=
    (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hj : IntegrableOn F (ball y s) ρ :=
    (hF.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hk : IntegrableOn (fun _ => D) (ball y s) ρ := integrableOn_const measure_ball_ne_top
  have h := hb.trans (setIntegral_mono_on hj (hi.add hk) measurableSet_ball (by
    intro x hx
    change f x + (L + 1) * ‖x - y‖ ^ 2 ≤ f x + (L + 1) * s ^ 2
    rw [mem_ball, dist_eq_norm] at hx
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hx.le 2) (by positivity)) _))
  simp only [Pi.add_apply] at h
  rw [integral_add hi hk, setIntegral_const, smul_eq_mul] at h
  rw [mul_sub]
  exact sub_le_iff_le_add.mpr h

end DifferentialGeometry.PDE.RicciFlow
end
