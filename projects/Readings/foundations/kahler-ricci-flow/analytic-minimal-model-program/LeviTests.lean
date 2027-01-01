/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # Directional Levi tests on a parameter strip

The spatial coordinates are real and J denotes multiplication by i.
The potential will only occur undifferentiated. Both derivatives act
on a smooth scalar test.
-/

open scoped ContDiff

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Twice the complex directional second derivative of a spatial test.
This normalization is suited to the real metric. -/
noncomputable def spatialWeight (J : E → E) (φ : E → ℝ) (v x : E) : ℝ :=
  (fderiv ℝ (fun y => fderiv ℝ φ y v) x v +
    fderiv ℝ (fun y => fderiv ℝ φ y (J v)) x (J v)) / 2

/-- Test of the complex Hessian in the direction (v,a+ib), using real lines.
The two directions are (v,a,b) and (Jv,-b,a). -/
noncomputable def leviTest (J : E → E) (Φ : E × ℝ × ℝ → ℝ) (v : E)
    (a b : ℝ) (x : E) (r q : ℝ) : ℝ :=
  (deriv (deriv (fun t : ℝ => Φ (x + t • v, r + t * a, q + t * b))) 0 +
    deriv (deriv (fun t : ℝ => Φ (x + t • J v, r + t * (-b), q + t * a))) 0) / 4

private theorem deriv_line {φ : E → ℝ} (h : Differentiable ℝ φ) (x v : E) :
    deriv (fun t : ℝ => φ (x + t • v)) = fun t => fderiv ℝ φ (x + t • v) v := by
  funext t
  have line : HasDerivAt (fun t : ℝ => x + t • v) v t := by
    simpa only [zero_add, one_smul, one_mul] using!
      (hasDerivAt_const t x).add ((hasDerivAt_id' t).smul_const v)
  exact ((h _).hasFDerivAt.comp_hasDerivAt t line).deriv

private theorem deriv_affine {ψ : ℝ → ℝ} (h : Differentiable ℝ ψ) (r a : ℝ) :
    deriv (fun t : ℝ => ψ (r + t * a)) = fun t => deriv ψ (r + t * a) * a := by
  funext t
  have line : HasDerivAt (fun t : ℝ => r + t * a) a t := by
    simpa only [zero_add, one_smul, one_mul] using!
      (hasDerivAt_const t r).add ((hasDerivAt_id' t).mul_const a)
  exact ((h _).hasDerivAt.comp t line).deriv

private theorem second_product {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (c : ℝ) :
    deriv (deriv (fun t => f t * g t * c)) 0 =
      (deriv (deriv f) 0 * g 0 + 2 * deriv f 0 * deriv g 0 + f 0 * deriv (deriv g) 0) * c := by
  have df := hf.differentiable (by simp)
  have dg := hg.differentiable (by simp)
  have df' := (hf.deriv' (n := ∞)).differentiable (by simp)
  have dg' := (hg.deriv' (n := ∞)).differentiable (by simp)
  have step : deriv (fun t => f t * g t * c) =
      fun t => (deriv f t * g t + f t * deriv g t) * c := by
    funext t
    exact (((df t).hasDerivAt.mul (dg t).hasDerivAt).mul_const c).deriv
  rw [step]
  refine Eq.trans ((((df' 0).hasDerivAt.mul (dg 0).hasDerivAt).add
    ((df 0).hasDerivAt.mul (dg' 0).hasDerivAt)).mul_const c).deriv ?_
  ring

private theorem second_separated {φ : E → ℝ} {ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (x v : E) (r a c : ℝ) :
    deriv (deriv (fun t : ℝ => φ (x + t • v) * ψ (r + t * a) * c)) 0 =
      (fderiv ℝ (fun y => fderiv ℝ φ y v) x v * ψ r +
        2 * fderiv ℝ φ x v * (deriv ψ r * a) + φ x * (deriv (deriv ψ) r * a * a)) * c := by
  have hf : ContDiff ℝ ∞ (fun t : ℝ => φ (x + t • v)) := by fun_prop
  have hg : ContDiff ℝ ∞ (fun t : ℝ => ψ (r + t * a)) := by fun_prop
  have df : Differentiable ℝ (fun y => fderiv ℝ φ y v) :=
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
  have dg := (hψ.deriv' (n := ∞)).differentiable (by simp)
  have dd : deriv (fun t => deriv ψ (r + t * a) * a) 0 =
      deriv (deriv ψ) (r + 0 * a) * a * a := by
    rw [deriv_mul_const_field, deriv_affine dg]
  rw [second_product hf hg, deriv_line (hφ.differentiable (by simp)),
    deriv_affine (hψ.differentiable (by simp)), deriv_line df, dd]
  simp

/-- The real mixed sign and both imaginary error terms before integration.
The imaginary terms are derivatives of the auxiliary test in q. -/
theorem leviTest_product (J : E → E) {φ : E → ℝ} {ψ χ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hχ : ContDiff ℝ ∞ χ)
    (v : E) (s : ℝ) (x : E) (r q : ℝ) :
    leviTest J (fun p => φ p.1 * ψ p.2.1 * χ p.2.2) v (-2 * s) 0 x r q =
      (spatialWeight J φ v x / 2 * ψ r - s * fderiv ℝ φ x v * deriv ψ r +
        s ^ 2 * φ x * deriv (deriv ψ) r) * χ q -
      s * fderiv ℝ φ x (J v) * ψ r * deriv χ q +
      s ^ 2 * φ x * ψ r * deriv (deriv χ) q := by
  unfold leviTest spatialWeight
  have e : (fun t : ℝ => φ (x + t • J v) * ψ r * χ (q + t * (-2 * s))) =
      fun t : ℝ => φ (x + t • J v) * χ (q + t * (-2 * s)) * ψ r := by
    funext t
    ring
  simp only [neg_zero, mul_zero, add_zero, e, second_separated hφ hψ, second_separated hφ hχ]
  ring

end Real
