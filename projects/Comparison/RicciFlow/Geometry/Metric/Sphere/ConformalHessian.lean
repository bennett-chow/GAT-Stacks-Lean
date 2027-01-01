/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.GradientEnergyDifferential
import RicciFlow.Geometry.Metric.Sphere.Hessian
import RicciFlow.Geometry.Manifold.PositiveSmoothFunctions
import DifferentialGeometry.Geometry.Metric.Conformal.Curvature
import DifferentialGeometry.Geometry.Curvature.RoundSphere
import DifferentialGeometry.Geometry.Operator.HessianComposition
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace

/-!
# The actual conformal Ricci equation produces a normalized sphere Hessian

On the round three-sphere, the conformal Einstein equation forces the genuine
positive denominator to have isotropic Hessian. Differentiating its actual
normalization energy proves that the affine Hessian coefficient is constant.
-/

noncomputable section
open scoped Manifold ContDiff RealInnerProductSpace
open Bundle Set DifferentialGeometry DifferentialGeometry.Geometry RoundThreeSphere
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

namespace SphereHessian

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩

/-- The smooth coefficient determined by the actual positive function and its gradient energy. -/
def normalizedHessianCoefficient
    (L : PositiveSmoothFunctions (EuclideanSpace ℝ (Fin 3)) Carrier) :
    C^∞⟮𝓡 3, Carrier; ℝ⟯ :=
  ⟨fun x => (2 : ℝ)⁻¹ * (PositiveSmoothFunctions.inv L).val x *
      (1 - (L.val x) ^ 2 + normGradSqFun (roundMetric (n := 3)) L.val x),
    (contMDiff_const.mul (PositiveSmoothFunctions.inv L).val.contMDiff).mul
      ((contMDiff_const.sub (L.val.contMDiff.pow 2)).add
        (normGradSqFun_contMDiff (roundMetric (n := 3)) L.val.contMDiff))⟩

/-- The coefficient is the literal expression involving the actual metric gradient. -/
theorem normalizedHessianCoefficient_apply
    (L : PositiveSmoothFunctions (EuclideanSpace ℝ (Fin 3)) Carrier) (x : Carrier) :
    normalizedHessianCoefficient L x =
      (1 - (L.val x) ^ 2 + normGradSqFun (roundMetric (n := 3)) L.val x) /
        (2 * L.val x) := by
  change (2 : ℝ)⁻¹ * (PositiveSmoothFunctions.inv L).val x *
    (1 - (L.val x) ^ 2 + normGradSqFun (roundMetric (n := 3)) L.val x) = _
  rw [PositiveSmoothFunctions.inv_apply]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The actual coefficient and positive function satisfy the pointwise normalization identity. -/
theorem normalizedHessianCoefficient_energy
    (L : PositiveSmoothFunctions (EuclideanSpace ℝ (Fin 3)) Carrier) (x : Carrier) :
    2 * normalizedHessianCoefficient L x * L.val x + (L.val x) ^ 2 -
      normGradSqFun (roundMetric (n := 3)) L.val x = 1 := by
  rw [normalizedHessianCoefficient_apply]
  have hL : L.val x ≠ 0 := (L.property x).ne'
  field_simp
  ring

private theorem deriv_exp_neg (t : ℝ) :
    deriv (fun z : ℝ => Real.exp (-z)) t = -Real.exp (-t) := by
  simpa only [Function.comp_def, mul_neg, mul_one] using
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).deriv

private theorem deriv_deriv_exp_neg (t : ℝ) :
    deriv (deriv (fun z : ℝ => Real.exp (-z))) t = Real.exp (-t) := by
  rw [show deriv (fun z : ℝ => Real.exp (-z)) = fun z => -Real.exp (-z) from
    funext deriv_exp_neg]
  convert (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg).deriv using 1 <;>
    simp [Function.comp_def]

private theorem hessFun_exp_neg (u : C^∞⟮𝓡 3, Carrier; ℝ⟯) (x : Carrier)
    (v w : TangentSpace (𝓡 3) x) :
    hessFun (roundMetric (n := 3)) (fun y => Real.exp (-u y)) x v w =
      Real.exp (-u x) * (mvfderiv (𝓡 3) u x v * mvfderiv (𝓡 3) u x w -
        hessFun (roundMetric (n := 3)) u x v w) := by
  have hc : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-t)) :=
    Real.contDiff_exp.comp contDiff_neg
  rw [hessFun_comp (roundMetric (n := 3)) hc u.contMDiff,
    deriv_deriv_exp_neg, deriv_exp_neg]
  ring

private theorem normGradSqFun_exp_neg (u : C^∞⟮𝓡 3, Carrier; ℝ⟯) (x : Carrier) :
    normGradSqFun (roundMetric (n := 3)) (fun y => Real.exp (-u y)) x =
      (Real.exp (-u x)) ^ 2 * normGradSqFun (roundMetric (n := 3)) u x := by
  have hgrad : gradFun (roundMetric (n := 3)) (fun y => Real.exp (-u y)) x =
      -Real.exp (-u x) • gradFun (roundMetric (n := 3)) u x := by
    have hφ : DifferentiableAt ℝ (fun t : ℝ => Real.exp (-t)) (u x) :=
      ((Real.hasDerivAt_exp (-u x)).comp (u x) (hasDerivAt_neg (u x))).differentiableAt
    have h := gradientFun_comp (roundMetric (n := 3)) hφ
      (u.contMDiff.mdifferentiableAt (by simp))
    rw [deriv_exp_neg] at h
    exact h
  rw [normGradSqFun_def, hgrad, normGradSqFun_def]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- Actual conformal Einstein curvature forces the isotropic Hessian of the positive denominator. -/
theorem hessFun_exp_neg_of_conformal_ricci (u : C^∞⟮𝓡 3, Carrier; ℝ⟯)
    (hRic : ∀ x (v w : TangentSpace (𝓡 3) x),
      ricciTensor (conformalMetric (roundMetric (n := 3)) u) x v w =
        2 * (conformalMetric (roundMetric (n := 3)) u).inner x v w)
    (x : Carrier) (v w : TangentSpace (𝓡 3) x) :
    hessFun (roundMetric (n := 3)) (PositiveSmoothFunctions.exp (-u)).val x v w =
      normalizedHessianCoefficient (PositiveSmoothFunctions.exp (-u)) x *
        (roundMetric (n := 3)).inner x v w := by
  let g := roundMetric (E := Ambient) (n := 3)
  let q := normGradSqFun g u x
  let d := laplacian (LeviCivita g) g u x
  let s := 2 * Real.exp (2 * u x) - 2 + d + q
  have heq : (fun y => gradFun g u y) = gradientFun g u := by funext y; rfl
  have hdiff (V W : TangentSpace (𝓡 3) x) :
      mvfderiv (𝓡 3) u x V * mvfderiv (𝓡 3) u x W - hessFun g u x V W =
        s * g.inner x V W := by
    have hr := hRic x V W
    rw [ricciTensor_conformalMetric, ricciTensor_roundSphere, conformalMetric_inner] at hr
    have hh := hessFun_eq_cov_grad g u.contMDiff x V W
    rw [heq] at hh
    change _ = g.inner x (LeviCivita g (gradientFun g u) x V) W at hh
    change _ = _ at hr
    rw [← hh] at hr
    norm_num only [finrank_euclideanSpace_fin, Nat.cast_ofNat] at hr
    dsimp only [s, d, q]
    nlinarith [hr]
  obtain ⟨B, hB⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  have htrace : q - d = 3 * s := by
    have hq := inner_gradFun_self_eq_sum_sq g u x B hB
    have hd := laplacian_eq_sum_hessFun g u u.contMDiff x B hB
    change q = _ at hq
    change d = _ at hd
    rw [hq, hd, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ _i : Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)), s := by
        apply Finset.sum_congr rfl
        intro i _
        have h := hdiff (B i) (B i)
        simpa only [pow_two, hB, ite_true, mul_one] using h
      _ = _ := by
        have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 := by
          change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
          simp
        simp [hdim]
  have hs : 2 * s = Real.exp (2 * u x) - 1 + q := by
    dsimp only [s] at htrace ⊢
    linarith
  have hexp : (Real.exp (-u x)) ^ 2 * Real.exp (2 * u x) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * (-u x) + 2 * u x = 0 by ring, Real.exp_zero]
  have hcoeff : normalizedHessianCoefficient (PositiveSmoothFunctions.exp (-u)) x =
      Real.exp (-u x) * s := by
    rw [normalizedHessianCoefficient_apply]
    change (1 - (Real.exp (-u x)) ^ 2 +
      normGradSqFun g (fun y => Real.exp (-u y)) x) / (2 * Real.exp (-u x)) = _
    rw [normGradSqFun_exp_neg]
    apply (div_eq_iff (mul_ne_zero (by norm_num) (Real.exp_ne_zero _))).mpr
    change 1 - (Real.exp (-u x)) ^ 2 + (Real.exp (-u x)) ^ 2 * q = _
    nlinarith [congrArg (fun t : ℝ => (Real.exp (-u x)) ^ 2 * t) hs]
  rw [hcoeff]
  change hessFun g (fun y => Real.exp (-u y)) x v w = _
  rw [hessFun_exp_neg, hdiff]
  ring

private theorem mvfderiv_coefficient_add_eq_zero
    (L : PositiveSmoothFunctions (EuclideanSpace ℝ (Fin 3)) Carrier)
    (hH : ∀ x (v w : TangentSpace (𝓡 3) x),
      hessFun (roundMetric (n := 3)) L.val x v w =
        normalizedHessianCoefficient L x * (roundMetric (n := 3)).inner x v w)
    (x : Carrier) :
    mvfderiv (𝓡 3) (fun y => normalizedHessianCoefficient L y + L.val y) x = 0 := by
  let rho := normalizedHessianCoefficient L
  let E := normGradSqFun (roundMetric (n := 3)) L.val
  have hL := L.val.contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0) (x := x)
  have hr := rho.contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0) (x := x)
  have hE := (normGradSqFun_contMDiff (roundMetric (n := 3))
    L.val.contMDiff).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0) (x := x)
  apply ContinuousLinearMap.ext
  intro v
  have he : (fun y => 2 * (rho y * L.val y) + L.val y * L.val y - E y) =
      fun _ : Carrier => (1 : ℝ) := by
    funext y
    have h := normalizedHessianCoefficient_energy L y
    dsimp only [rho, E]
    nlinarith [h]
  have hd := congrArg (fun f : Carrier → ℝ => mvfderiv (𝓡 3) f x v) he
  rw [mvfderiv_const] at hd
  change mvfderiv (𝓡 3) (((fun y => 2 * (rho y * L.val y)) +
    (fun y => L.val y * L.val y)) - E) x v = 0 at hd
  have hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => 2 * (rho y * L.val y)) x :=
    mdifferentiableAt_const.mul (hr.mul hL)
  have hll : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => L.val y * L.val y) x := hL.mul hL
  change MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) E x at hE
  rw [mvfderiv_sub (hp.add hll) hE, mvfderiv_add hp hll] at hd
  dsimp only [E] at hd
  simp only [sub_apply, add_apply] at hd
  have hrl : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => rho y * L.val y) x := hr.mul hL
  rw [mvfderiv_const_mul_apply 2 v hrl, Operator.mvfderiv_mul v hr hL,
    Operator.mvfderiv_mul v hL hL, mvfderiv_normGradSqFun] at hd
  rw [hH, (roundMetric (n := 3)).symm x v, inner_gradientFun] at hd
  change mvfderiv (𝓡 3) ((rho : Carrier → ℝ) + (L.val : Carrier → ℝ)) x v = 0
  rw [mvfderiv_add hr hL]
  change mvfderiv (𝓡 3) rho x v + mvfderiv (𝓡 3) L.val x v = 0
  have hmul : (2 * L.val x) *
      (mvfderiv (𝓡 3) rho x v + mvfderiv (𝓡 3) L.val x v) = 0 := by
    dsimp only [rho] at hd ⊢
    nlinarith [hd]
  exact (mul_eq_zero.mp hmul).resolve_left
    (mul_ne_zero (by norm_num) (L.property x).ne')

private local instance : ConnectedSpace Carrier := by
  apply isConnected_iff_connectedSpace.mp
  apply isConnected_sphere
  · rw [← Module.finrank_eq_rank]
    simp [Ambient]
  · norm_num

/-- Actual conformal Einstein curvature supplies a single constant and genuine normalized energy. -/
theorem exists_normalizationConstant_of_conformal_ricci (u : C^∞⟮𝓡 3, Carrier; ℝ⟯)
    (hRic : ∀ x (v w : TangentSpace (𝓡 3) x),
      ricciTensor (conformalMetric (roundMetric (n := 3)) u) x v w =
        2 * (conformalMetric (roundMetric (n := 3)) u).inner x v w) :
    ∃ a : ℝ,
      (∀ x, a = normalizedHessianCoefficient (PositiveSmoothFunctions.exp (-u)) x +
        (PositiveSmoothFunctions.exp (-u)).val x) ∧
      (∀ x (v w : TangentSpace (𝓡 3) x),
        hessFun (roundMetric (n := 3)) (PositiveSmoothFunctions.exp (-u)).val x v w =
          (a - (PositiveSmoothFunctions.exp (-u)).val x) *
            (roundMetric (n := 3)).inner x v w) ∧
      ∀ x, 2 * a * (PositiveSmoothFunctions.exp (-u)).val x -
        ((PositiveSmoothFunctions.exp (-u)).val x) ^ 2 -
        normGradSqFun (roundMetric (n := 3)) (PositiveSmoothFunctions.exp (-u)).val x = 1 := by
  let L := PositiveSmoothFunctions.exp (-u)
  let rho := normalizedHessianCoefficient L
  have hH := hessFun_exp_neg_of_conformal_ricci u hRic
  have hconst (x y : Carrier) : rho x + L.val x = rho y + L.val y := by
    exact Manifold.eq_of_mvfderiv_eq_zero
      ((rho.contMDiff.add L.val.contMDiff).mdifferentiable (by simp))
      (mvfderiv_coefficient_add_eq_zero L hH) x y
  let a := rho (basisPoint 0) + L.val (basisPoint 0)
  have ha (x : Carrier) : a = rho x + L.val x := hconst _ _
  refine ⟨a, ha, ?_, ?_⟩
  · intro x v w
    rw [hH]
    change rho x * _ = (a - L.val x) * _
    rw [ha x]
    ring
  · intro x
    have he := normalizedHessianCoefficient_energy L x
    change 2 * a * L.val x - (L.val x) ^ 2 -
      normGradSqFun (roundMetric (n := 3)) L.val x = 1
    rw [ha x]
    dsimp only [rho]
    nlinarith [he]

end SphereHessian
