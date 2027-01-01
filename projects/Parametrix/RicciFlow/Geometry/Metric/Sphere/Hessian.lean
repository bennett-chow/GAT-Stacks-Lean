/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.ZeroDerivative
import RicciFlow.Geometry.Metric.Sphere.AffineCoordinates
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Shape
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Hessian rigidity on the round three-sphere

The actual round Hessian equation reconstructs a fixed ambient linear function.
The proof uses the metric gradient, actual sphere inclusion and Gauss formula.
-/

noncomputable section
open Set Bundle
open scoped Manifold ContDiff InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RoundThreeSphere

namespace SphereHessian

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩
private local instance : CompactSpace Carrier := Metric.sphere.compactSpace _ _

private theorem tangent_orthogonal (x : Carrier) (v : TangentSpace (𝓡 3) x) :
    ⟪x.val, dIncl (n := 3) x v⟫_ℝ = 0 := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  rw [← range_mvfderiv_subtypeVal (n := 3) x]
  exact ⟨v, rfl⟩

private theorem inner_self (x : Carrier) : ⟪x.val, x.val⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq]
  have h : ‖x.val‖ = 1 := norm_inclusion x
  rw [h]
  norm_num

/-- The intrinsic gradient of a height function is the tangential projection of its coefficient. -/
theorem dIncl_gradient_innerCoordFun (b : Ambient) (x : Carrier) :
    dIncl (n := 3) x (gradientFun (roundMetric (n := 3)) (innerCoordFun (n := 3) b) x) =
      b - ⟪b, x.val⟫_ℝ • x.val := by
  have hW : b - ⟪b, x.val⟫_ℝ • x.val ∈ (ℝ ∙ x.val)ᗮ := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_sub_right, real_inner_smul_right, inner_self]
    have hc : ⟪x.val, b⟫_ℝ = ⟪b, x.val⟫_ℝ := real_inner_comm _ _
    rw [hc, mul_one, sub_self]
  let v := (dInclEquiv (n := 3) x).symm ⟨b - ⟪b, x.val⟫_ℝ • x.val, hW⟩
  have hv : dIncl (n := 3) x v = b - ⟪b, x.val⟫_ℝ • x.val := by
    change ((dInclEquiv (n := 3) x) v).val = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hgrad : gradientFun (roundMetric (n := 3)) (innerCoordFun (n := 3) b) x = v := by
    apply SmoothRiemannianMetric.eq_of_inner_eq (roundMetric (n := 3))
    intro w
    rw [inner_gradientFun]
    change mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (innerCoordFun (n := 3) b) x w = _
    rw [mfderiv_innerCoordFun, roundMetric_inner, hv]
    simp only [inner_sub_left, real_inner_smul_left, tangent_orthogonal, mul_zero, sub_zero]
    rfl
  rw [hgrad, hv]

/-- The actual round Hessian of a height is minus the height times the round metric. -/
theorem hessFun_innerCoordFun (b : Ambient) (x : Carrier)
    (v w : TangentSpace (𝓡 3) x) :
    hessFun (roundMetric (n := 3)) (innerCoordFun (n := 3) b) x v w =
      -innerCoordFun (n := 3) b x * (roundMetric (n := 3)).inner x v w := by
  let f := innerCoordFun (n := 3) b
  let Y := gradientFun (roundMetric (n := 3)) f
  have hY : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun y => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) y (Y y)) x :=
    (gradientFun_smooth (roundMetric (n := 3)) f.contMDiff).mdifferentiableAt (by simp)
  have he : dInclField (n := 3) Y = fun y => b - f y • y.val := by
    funext y
    exact dIncl_gradient_innerCoordFun b y
  have hf := f.contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0) (x := x)
  have hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Ambient) (Subtype.val : Carrier → Ambient) x :=
    (contMDiff_coe_sphere (n := 3) (m := ∞)).mdifferentiableAt (by simp)
  have hD : ambDeriv (n := 3) Y x v =
      -(f x • dIncl (n := 3) x v + mvfderiv (𝓡 3) f x v • x.val) := by
    rw [ambDeriv_apply, he]
    change mvfderiv (𝓡 3) ((fun _ : Carrier => b) -
      ((f : Carrier → ℝ) • (Subtype.val : Carrier → Ambient))) x v = _
    rw [mvfderiv_sub mdifferentiableAt_const (hf.smul hi),
      mvfderiv_const, mvfderiv_smul hf hi, zero_sub]
    rfl
  have hGauss := ambDeriv_gauss (n := 3) hY v
  rw [projConn_eq_metricCov hY v] at hGauss
  have hpair : roundInner (n := 3) x (Y x) v = mvfderiv (𝓡 3) f x v := by
    exact inner_gradientFun (roundMetric (n := 3)) f x v
  rw [hpair, hD] at hGauss
  have hcov : dIncl (n := 3) x (LeviCivita (roundMetric (n := 3)) Y x v) =
      -f x • dIncl (n := 3) x v := by
    calc
      _ = -(f x • dIncl (n := 3) x v + mvfderiv (𝓡 3) f x v • x.val) +
          mvfderiv (𝓡 3) f x v • x.val := (sub_eq_iff_eq_add).mp hGauss.symm
      _ = _ := by module
  rw [hessFun_eq_cov_grad (roundMetric (n := 3)) f.contMDiff, roundMetric_inner]
  change ⟪dIncl (n := 3) x (LeviCivita (roundMetric (n := 3)) Y x v),
    dIncl (n := 3) x w⟫_ℝ = _
  rw [hcov, real_inner_smul_left, roundMetric_inner]

/-- The actual height-gradient energy is the ambient coefficient norm minus its normal part. -/
theorem normGradSqFun_innerCoordFun (b : Ambient) (x : Carrier) :
    normGradSqFun (roundMetric (n := 3)) (innerCoordFun (n := 3) b) x =
      ‖b‖ ^ 2 - (innerCoordFun (n := 3) b x) ^ 2 := by
  rw [normGradSqFun_def, roundMetric_inner]
  change ⟪dIncl (n := 3) x (gradientFun (roundMetric (n := 3))
      (innerCoordFun (n := 3) b) x),
    dIncl (n := 3) x (gradientFun (roundMetric (n := 3))
      (innerCoordFun (n := 3) b) x)⟫_ℝ = _
  rw [dIncl_gradient_innerCoordFun]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, inner_self]
  have hc : ⟪x.val, b⟫_ℝ = ⟪b, x.val⟫_ℝ := real_inner_comm _ _
  rw [hc, real_inner_self_eq_norm_sq]
  change _ = ‖b‖ ^ 2 - ⟪b, x.val⟫_ℝ ^ 2
  ring

/-- The ambient vector reconstructed from the actual intrinsic gradient and scalar value. -/
def gradientReconstruction (f : C^∞⟮𝓡 3, Carrier; ℝ⟯) (x : Carrier) : Ambient :=
  dIncl (n := 3) x (gradientFun (roundMetric (n := 3)) f x) + f x • x.val

private theorem reconstruction_derivative_zero (f : C^∞⟮𝓡 3, Carrier; ℝ⟯)
    (hf : ∀ x v w, hessFun (roundMetric (n := 3)) f x v w =
      -f x * (roundMetric (n := 3)).inner x v w) (x : Carrier) :
    mvfderiv (𝓡 3) (gradientReconstruction f) x = 0 := by
  let Y := gradientFun (roundMetric (n := 3)) f
  have hY : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun y => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) y (Y y)) x :=
    (gradientFun_smooth (roundMetric (n := 3)) f.contMDiff).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Ambient) (Subtype.val : Carrier → Ambient) x :=
    (contMDiff_coe_sphere (n := 3) (m := ∞)).mdifferentiableAt (by simp)
  have hfd := f.contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0) (x := x)
  apply ContinuousLinearMap.ext
  intro v
  have hcov : LeviCivita (roundMetric (n := 3)) Y x v = -f x • v := by
    apply SmoothRiemannianMetric.eq_of_inner_eq (roundMetric (n := 3))
    intro w
    have hh := hf x v w
    rw [hessFun_eq_cov_grad (roundMetric (n := 3)) f.contMDiff] at hh
    have heq : (fun y => gradFun (roundMetric (n := 3)) f y) = Y := by
      funext y
      rfl
    rw [heq] at hh
    simpa only [map_smul, smul_apply, smul_eq_mul] using hh
  have hg := ambDeriv_gauss (n := 3) hY v
  rw [projConn_eq_metricCov hY v] at hg
  change ambDeriv Y x v = dIncl (n := 3) x (LeviCivita (roundMetric (n := 3)) Y x v) -
    (roundMetric (n := 3)).inner x (Y x) v • x.val at hg
  rw [hcov, map_smul, inner_gradientFun] at hg
  change mvfderiv (𝓡 3) (dInclField (n := 3) Y +
    (f : Carrier → ℝ) • (Subtype.val : Carrier → Ambient)) x v = 0
  rw [mvfderiv_add (dInclField_mdifferentiableAt hY) (hfd.smul hi), mvfderiv_smul hfd hi]
  change ambDeriv (n := 3) Y x v +
    (f x • dIncl (n := 3) x v + mvfderiv (𝓡 3) f x v • x.val) = 0
  rw [hg]
  module

private theorem reconstruction_differentiable (f : C^∞⟮𝓡 3, Carrier; ℝ⟯) :
    MDifferentiable (𝓡 3) 𝓘(ℝ, Ambient) (gradientReconstruction f) := by
  intro x
  have hY : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun y => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) y
        (gradientFun (roundMetric (n := 3)) f y)) x :=
    (gradientFun_smooth (roundMetric (n := 3)) f.contMDiff).mdifferentiableAt (by simp)
  exact (dInclField_mdifferentiableAt hY).add
    ((f.contMDiff.mdifferentiableAt (by simp)).smul
      ((contMDiff_coe_sphere (n := 3) (m := ∞)).mdifferentiableAt (by simp)))

private local instance : ConnectedSpace Carrier := by
  apply isConnected_iff_connectedSpace.mp
  apply isConnected_sphere
  · rw [← Module.finrank_eq_rank]
    simp [Ambient]
  · norm_num

/-- The actual reconstruction is independent of the sphere point under the Hessian equation. -/
theorem gradientReconstruction_eq (f : C^∞⟮𝓡 3, Carrier; ℝ⟯)
    (hf : ∀ x v w, hessFun (roundMetric (n := 3)) f x v w =
      -f x * (roundMetric (n := 3)).inner x v w) (x y : Carrier) :
    gradientReconstruction f x = gradientReconstruction f y :=
  Manifold.eq_of_mvfderiv_eq_zero (reconstruction_differentiable f)
    (reconstruction_derivative_zero f hf) x y

/-- The global homogeneous Hessian equation characterizes a unique actual ambient height. -/
theorem hessian_eq_neg_mul_iff (f : C^∞⟮𝓡 3, Carrier; ℝ⟯) :
    (∀ x v w, hessFun (roundMetric (n := 3)) f x v w =
      -f x * (roundMetric (n := 3)).inner x v w) ↔
      ∃! b : Ambient, f = innerCoordFun (n := 3) b := by
  constructor
  · intro hf
    let b := gradientReconstruction f (basisPoint 0)
    have hb : f = innerCoordFun (n := 3) b := by
      apply DFunLike.ext
      intro x
      change f x = ⟪b, x.val⟫_ℝ
      have hr : b = gradientReconstruction f x := gradientReconstruction_eq f hf _ _
      rw [hr, gradientReconstruction, inner_add_left, real_inner_smul_left, inner_self]
      have ht : ⟪dIncl (n := 3) x (gradientFun (roundMetric (n := 3)) f x), x.val⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact tangent_orthogonal _ _
      rw [ht, zero_add, mul_one]
    refine ⟨b, hb, ?_⟩
    intro y hy
    have he := congrArg heightCoefficient (hy.symm.trans hb)
    simpa only [heightCoefficient_innerCoordFun] using he
  · rintro ⟨b, rfl, _⟩
    exact hessFun_innerCoordFun b

/-- For a height, the actual reconstructed ambient vector is its coefficient at every point. -/
@[simp] theorem gradientReconstruction_innerCoordFun (b : Ambient) (x : Carrier) :
    gradientReconstruction (innerCoordFun (n := 3) b) x = b := by
  rw [gradientReconstruction, dIncl_gradient_innerCoordFun]
  change b - ⟪b, x.val⟫_ℝ • x.val + ⟪b, x.val⟫_ℝ • x.val = b
  exact sub_add_cancel _ _

/-- The actual gradient reconstruction agrees with finite evaluation coefficient extraction. -/
theorem gradientReconstruction_eq_heightCoefficient (f : C^∞⟮𝓡 3, Carrier; ℝ⟯)
    (hf : ∀ x v w, hessFun (roundMetric (n := 3)) f x v w =
      -f x * (roundMetric (n := 3)).inner x v w) (x : Carrier) :
    gradientReconstruction f x = heightCoefficient f := by
  obtain ⟨b, rfl, _⟩ := (hessian_eq_neg_mul_iff f).mp hf
  rw [gradientReconstruction_innerCoordFun, heightCoefficient_innerCoordFun]

/-- An actual affine height has the shifted round Hessian, with the displayed constant. -/
theorem hessFun_affine (a : ℝ) (b : Ambient) (L : C^∞⟮𝓡 3, Carrier; ℝ⟯)
    (hL : ∀ x, L x = a + ⟪b, x.val⟫_ℝ) (x : Carrier)
    (v w : TangentSpace (𝓡 3) x) :
    hessFun (roundMetric (n := 3)) L x v w =
      (a - L x) * (roundMetric (n := 3)).inner x v w := by
  have he : (L : Carrier → ℝ) = fun y => a + innerCoordFun (n := 3) b y := funext hL
  rw [he, Connection.hessFun_add_const (roundMetric (n := 3)) a isOpen_univ
    (innerCoordFun (n := 3) b).contMDiff.contMDiffOn (mem_univ x),
    hessFun_innerCoordFun]
  change -⟪b, x.val⟫_ℝ * _ = (a - (a + ⟪b, x.val⟫_ℝ)) * _
  ring

/-- The affine round Hessian equation characterizes a unique ambient affine coefficient. -/
theorem hessian_eq_affine_iff (a : ℝ) (L : C^∞⟮𝓡 3, Carrier; ℝ⟯) :
    (∀ x v w, hessFun (roundMetric (n := 3)) L x v w =
      (a - L x) * (roundMetric (n := 3)).inner x v w) ↔
      ∃! b : Ambient, ∀ x, L x = a + ⟪b, x.val⟫_ℝ := by
  constructor
  · intro hL
    let f : C^∞⟮𝓡 3, Carrier; ℝ⟯ :=
      ⟨fun x => -a + L x, contMDiff_const.add L.contMDiff⟩
    have hf : ∀ x v w, hessFun (roundMetric (n := 3)) f x v w =
        -f x * (roundMetric (n := 3)).inner x v w := by
      intro x v w
      change hessFun (roundMetric (n := 3)) (fun y => -a + L y) x v w = _
      rw [Connection.hessFun_add_const (roundMetric (n := 3)) (-a) isOpen_univ
        L.contMDiff.contMDiffOn (mem_univ x), hL]
      change (a - L x) * _ = -(-a + L x) * _
      ring
    obtain ⟨b, hb, _⟩ := (hessian_eq_neg_mul_iff f).mp hf
    have hrep : ∀ x, L x = a + ⟪b, x.val⟫_ℝ := by
      intro x
      have hx := DFunLike.congr_fun hb x
      change -a + L x = ⟪b, x.val⟫_ℝ at hx
      linarith
    refine ⟨b, hrep, ?_⟩
    intro y hy
    exact (coefficient_affine a y L hy).symm.trans (coefficient_affine a b L hrep)
  · rintro ⟨b, hb, _⟩
    exact hessFun_affine a b L hb

/-- The actual round gradient energy of an affine height is independent of its constant shift. -/
theorem normGradSqFun_affine (a : ℝ) (b : Ambient) (L : C^∞⟮𝓡 3, Carrier; ℝ⟯)
    (hL : ∀ x, L x = a + ⟪b, x.val⟫_ℝ) (x : Carrier) :
    normGradSqFun (roundMetric (n := 3)) L x = ‖b‖ ^ 2 - ⟪b, x.val⟫_ℝ ^ 2 := by
  have he : (L : Carrier → ℝ) = fun y => a + innerCoordFun (n := 3) b y := funext hL
  have hgrad : gradFun (roundMetric (n := 3)) L x =
      gradFun (roundMetric (n := 3)) (innerCoordFun (n := 3) b) x := by
    rw [he, Connection.gradFun_add (roundMetric (n := 3)) mdifferentiableAt_const
      ((innerCoordFun (n := 3) b).contMDiff.mdifferentiableAt (by simp)),
      Connection.gradFun_const, zero_add]
  rw [normGradSqFun_def, hgrad]
  exact normGradSqFun_innerCoordFun b x

/-- The normalized affine energy is the constant Lorentzian coefficient norm at every point. -/
theorem affine_energy (a : ℝ) (b : Ambient) (L : C^∞⟮𝓡 3, Carrier; ℝ⟯)
    (hL : ∀ x, L x = a + ⟪b, x.val⟫_ℝ) (x : Carrier) :
    2 * a * L x - (L x) ^ 2 - normGradSqFun (roundMetric (n := 3)) L x =
      a ^ 2 - ‖b‖ ^ 2 := by
  rw [normGradSqFun_affine a b L hL, hL]
  ring

/-- Strict positivity of an affine height on the whole unit sphere is exactly the strict cone. -/
theorem affine_pos_iff (a : ℝ) (b : Ambient) :
    (∀ x : Carrier, 0 < a + ⟪b, x.val⟫_ℝ) ↔ ‖b‖ < a := by
  constructor
  · intro h
    by_cases hb : b = 0
    · simpa [hb] using h (basisPoint 0)
    · have hn : 0 < ‖b‖ := norm_pos_iff.mpr hb
      let x : Carrier := ⟨(-‖b‖⁻¹) • b, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_neg, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']⟩
      have hx := h x
      change 0 < a + ⟪b, (-‖b‖⁻¹) • b⟫_ℝ at hx
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hx
      have he : -‖b‖⁻¹ * ‖b‖ ^ 2 = -‖b‖ := by field_simp
      rw [he] at hx
      linarith
  · intro hab x
    have hbound := neg_le_of_abs_le (abs_real_inner_le_norm b x.val)
    have hx : ‖x.val‖ = 1 := norm_inclusion x
    rw [hx, mul_one] at hbound
    linarith

end SphereHessian
