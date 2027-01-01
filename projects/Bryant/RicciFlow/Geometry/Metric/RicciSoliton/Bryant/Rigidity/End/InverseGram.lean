/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.CartesianMixed
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # The inverse Gram map in the weak mixed-strain equation

Coercivity controls the dual-to-vector inverse with the same constant. Differentiating
the inverse identity costs two inverse factors and one derivative of the metric.
-/

noncomputable section
open Filter Function
open scoped Topology ContDiff RealInnerProductSpace

namespace BryantBlueprint

abbrev CartesianCovector := Euc 4 →L[ℝ] ℝ

/-- A coercive real bilinear form identifies vectors with continuous covectors. -/
theorem gram_invertible_of_coercive (G : CartesianBilinear) {J : ℝ}
    (hc : ∀ v, ‖v‖ ^ 2 ≤ J * G v v) : G.IsInvertible := by
  have hi : Injective G := by
    apply (injective_iff_map_eq_zero G).mpr
    intro v hv
    have h := hc v
    rw [hv, zero_apply, mul_zero] at h
    exact norm_eq_zero.mp (by nlinarith only [h, norm_nonneg v])
  have hd : Module.finrank ℝ (Euc 4) = Module.finrank ℝ CartesianCovector :=
    (InnerProductSpace.toDual ℝ (Euc 4)).toLinearEquiv.finrank_eq
  let e := G.toLinearMap.linearEquivOfInjective hi hd
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

/-- The operator norm bound on the inverse follows directly from coercivity,
including in non-orthonormal fixed coordinates. -/
theorem norm_inverseGram_le (G : CartesianBilinear) {J : ℝ} (hJ : 0 ≤ J)
    (hc : ∀ v, ‖v‖ ^ 2 ≤ J * G v v) : ‖G.inverse‖ ≤ J := by
  have hi := gram_invertible_of_coercive G hc
  refine G.inverse.opNorm_le_bound hJ fun ℓ => ?_
  let v := G.inverse ℓ
  have hh : ℓ = G v := hi.inverse_apply_eq.mp rfl
  have hb := hc v
  rw [← hh] at hb
  have hℓ := ℓ.le_opNorm v
  rw [Real.norm_eq_abs] at hℓ
  have h := hb.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hℓ) hJ)
  by_cases hv : ‖v‖ = 0
  · change ‖v‖ ≤ _
    rw [hv]
    positivity
  · exact (le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using h)
      (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)) : ‖v‖ ≤ J * ‖ℓ‖)

/-- A differentiated inverse covector is obtained by differentiating
`G(y) (G(y)⁻¹ ℓ) = ℓ` on the actual exterior. -/
theorem fderiv_inverseGram_covector (G : Euc 4 → CartesianBilinear) {x : Euc 4}
    (hG : ContDiffAt ℝ ∞ G x) (hi : ∀ᶠ y in 𝓝 x, (G y).IsInvertible)
    (ℓ : CartesianCovector) (v : Euc 4) :
    fderiv ℝ (fun y => (G y).inverse ℓ) x v =
      -(G x).inverse (fderiv ℝ G x v ((G x).inverse ℓ)) := by
  let F (y : Euc 4) := (G y).inverse ℓ
  have hx := hi.self_of_nhds
  have hF : ContDiffAt ℝ ∞ F x :=
    ((hx.contDiffAt_map_inverse.comp x hG).clm_apply contDiffAt_const)
  have he : (fun y => G y (F y)) =ᶠ[𝓝 x] (fun _ => ℓ) :=
    hi.mono fun y hy => (hy.inverse_apply_eq.mp rfl).symm
  have hg := (hG.differentiableAt (by simp)).hasFDerivAt.clm_apply
    ((hF.differentiableAt (by simp)).hasFDerivAt)
  have hzero := congrArg (fun q : Euc 4 →L[ℝ] CartesianCovector => q v)
    (hg.fderiv.symm.trans (he.fderiv_eq.trans (fderiv_const_apply _)))
  change G x (fderiv ℝ F x v) + fderiv ℝ G x v (F x) = 0 at hzero
  change fderiv ℝ F x v = -(G x).inverse (fderiv ℝ G x v (F x))
  rw [← map_neg]
  apply (hx.inverse_apply_eq.mpr _).symm
  exact (eq_neg_of_add_eq_zero_left hzero).symm

end BryantBlueprint
