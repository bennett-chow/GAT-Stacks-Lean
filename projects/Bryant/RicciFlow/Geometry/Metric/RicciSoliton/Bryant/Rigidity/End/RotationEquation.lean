/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.AngularLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.InverseGram

/-! # Exact Euler equation for the angular error

The dual angular test vector is obtained by inverting the true Gram form and
projecting onto the tangent sphere. This eliminates the angular metric from the
mixed equation and leaves a derivative only of the scalar radial action.
-/

noncomputable section
open Filter
open scoped RealInnerProductSpace Topology ContDiff

namespace BryantBlueprint

/-- Projecting an inverse Gram covector into the Euclidean tangent plane.
The normal and tangential blocks of the true Gram form are orthogonal. -/
def angularDual (G : Euc 4 → CartesianBilinear) (x e : Euc 4) : Euc 4 :=
  NormalEndChart.angularPart (radialDirection x) ((G x).inverse (innerSL ℝ e))

/-- The scalar Euler equation uses the component in each fixed Cartesian vector. -/
def angularErrorComponent (W : Euc 4 → Euc 4) (A : Euc 4 →L[ℝ] Euc 4)
    (e : Euc 4) (x : Euc 4) : ℝ := inner ℝ e (angularError W A x)

theorem radialDirection_deriv_along_self {x : Euc 4} (hx : 0 < ‖x‖) :
    fderiv ℝ radialDirection x (radialDirection x) = 0 := by
  rw [fderiv_radialDirection_apply hx, real_inner_self_eq_norm_sq, norm_radialDirection hx]
  simp

theorem angularField_contDiffAt {W : Euc 4 → Euc 4} {x : Euc 4} (hx : 0 < ‖x‖)
    (hW : ContDiffAt ℝ ∞ W x) : ContDiffAt ℝ ∞ (angularField W) x := by
  have hn := contDiffAt_norm ℝ (n := ∞) (norm_pos_iff.mp hx)
  have hν : ContDiffAt ℝ ∞ radialDirection x := (hn.inv hx.ne').smul contDiffAt_id
  exact (hn.inv hx.ne').smul (hW.sub ((hν.inner ℝ hW).smul hν))

theorem angularField_perp {W : Euc 4 → Euc 4} {x : Euc 4} (hx : 0 < ‖x‖) :
    inner ℝ (radialDirection x) (angularField W x) = 0 := by
  simp [angularField, radialFieldAction, real_inner_smul_right, inner_sub_right,
    norm_radialDirection hx]

theorem angularField_radial_deriv_perp (W : Euc 4 → Euc 4) {x : Euc 4}
    (hx : 0 < ‖x‖) (hW : ContDiffAt ℝ ∞ W x) :
    inner ℝ (radialDirection x)
      (fderiv ℝ (angularField W) x (radialDirection x)) = 0 := by
  let n := radialDirection x
  let V := angularField W
  have hd := (differentiableAt_radialDirection hx).hasFDerivAt.inner ℝ
    ((angularField_contDiffAt hx hW).differentiableAt (by simp)).hasFDerivAt
  have he : (fun y => inner ℝ (radialDirection y) (V y)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy using
      angularField_perp hy
  have h := congrArg (fun L : Euc 4 →L[ℝ] ℝ => L n)
    (hd.fderiv.symm.trans (he.fderiv_eq.trans (fderiv_const_apply _)))
  change inner ℝ n (fderiv ℝ V x n) + inner ℝ (fderiv ℝ radialDirection x n) (V x) = 0 at h
  rw [show fderiv ℝ radialDirection x n = 0 from radialDirection_deriv_along_self hx,
    inner_zero_left, add_zero] at h
  exact h

theorem angularDual_inner_apply (G : Euc 4 → CartesianBilinear) {x z : Euc 4}
    (hG : (G x).IsInvertible) (hsym : ∀ u v, G x u v = G x v u)
    (horth : G x (radialDirection x) z = 0) (e : Euc 4) :
    G x z (angularDual G x e) = inner ℝ e z := by
  let n := radialDirection x
  let y := (G x).inverse (innerSL ℝ e)
  have hz : G x z n = 0 := (hsym z n).trans horth
  have h₁ : G x y = innerSL ℝ e := (hG.inverse_apply_eq.mp rfl).symm
  change G x z (y - inner ℝ n y • n) = _
  rw [map_sub, map_smul, smul_eq_mul, hz, mul_zero, sub_zero, hsym z y, h₁]
  rfl

theorem euler_angularErrorComponent (G : Euc 4 → CartesianBilinear) (a : Euc 4 → ℝ)
    (W : Euc 4 → Euc 4) (A : Euc 4 →L[ℝ] Euc 4) (e : Euc 4) {x : Euc 4}
    (hx : 0 < ‖x‖) (hG : ContDiffAt ℝ ∞ G x) (hW : ContDiffAt ℝ ∞ W x)
    (ha : DifferentiableAt ℝ a x) (hi : (G x).IsInvertible)
    (hsym : ∀ u v, G x u v = G x v u)
    (hnorm : ∀ᶠ y in 𝓝 x, ∀ z, G y (radialDirection y) z =
      a y * inner ℝ (radialDirection y) z) :
    fderiv ℝ (angularErrorComponent W A e) x x =
      cartesianStrain G W x (radialDirection x) (angularDual G x e) -
      a x * fderiv ℝ (radialFieldAction W) x (angularDual G x e) := by
  let n := radialDirection x
  let z := angularDual G x e
  let V := angularField W
  let q := fderiv ℝ V x n
  have hν := differentiableAt_radialDirection hx
  have hV := (angularField_contDiffAt hx hW).differentiableAt (by simp)
  have hz : inner ℝ n z = 0 := by
    simp [n, z, angularDual, NormalEndChart.angularPart, inner_sub_right, real_inner_smul_right,
      norm_radialDirection hx]
  have hq : G x n q = 0 := by
    rw [hnorm.self_of_nhds q, angularField_radial_deriv_perp W hx hW, mul_zero]
  have hm := cartesianStrain_mixed G a W hx (hG.differentiableAt (by simp)) ha
    (hW.differentiableAt (by simp)) hnorm z hz
  rw [angularDual_inner_apply G hi hsym hq e] at hm
  have hE := ((innerSL ℝ e).hasFDerivAt.comp x
    (hV.hasFDerivAt.sub (A.hasFDerivAt.comp x hν.hasFDerivAt))).fderiv
  change fderiv ℝ (angularErrorComponent W A e) x = _ at hE
  rw [hE]
  have hr : x = ‖x‖ • n := by simp [n, radialDirection, smul_smul, hx.ne']
  change inner ℝ e (fderiv ℝ V x x - A (fderiv ℝ radialDirection x x)) = _
  have hVx : fderiv ℝ V x x = ‖x‖ • q := (congrArg (fderiv ℝ V x) hr).trans (map_smul ..)
  conv_lhs => rw [hVx,
    show fderiv ℝ radialDirection x x = 0 from by
      calc
        _ = fderiv ℝ radialDirection x (‖x‖ • n) := congrArg _ hr
        _ = 0 := by rw [map_smul, radialDirection_deriv_along_self hx, smul_zero],
    map_zero, sub_zero, real_inner_smul_right]
  linarith only [hm]

end BryantBlueprint
