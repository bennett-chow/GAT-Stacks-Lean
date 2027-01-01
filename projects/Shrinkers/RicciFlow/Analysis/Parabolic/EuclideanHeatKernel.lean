/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.Euclidean
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.PDE
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Smoothness and the intrinsic Euclidean heat equation -/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped ContDiff Manifold
namespace DifferentialGeometry.Analysis.Parabolic.Euclidean
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem heatKernel_eq_rpow {t : ℝ} (ht : 0 < t) (z : V) :
    heatKernel t z = (4 * Real.pi * t) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
      Real.exp (-‖z‖ ^ 2 / (4 * t)) := by
  have hsqrt : (Real.sqrt t) ^ Module.finrank ℝ V =
      t ^ ((Module.finrank ℝ V : ℝ) / 2) := by
    rw [Real.rpow_div_two_eq_sqrt _ ht.le, Real.rpow_natCast]
  unfold heatKernel heatScale baseHeat baseHeatMass
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt ht.le, hsqrt]
  have he : -(4 : ℝ)⁻¹ * (t⁻¹ * ‖z‖ ^ 2) = -‖z‖ ^ 2 / (4 * t) := by ring
  rw [he]
  have hpi : Real.pi / (4 : ℝ)⁻¹ = 4 * Real.pi := by ring
  rw [hpi, ← mul_assoc]
  congr 1
  rw [neg_div, Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) ht.le,
    mul_inv_rev]

theorem heatKernel_contDiff_space (t : ℝ) : ContDiff ℝ ∞ (heatKernel (V := V) t) := by
  unfold heatKernel baseHeat
  have hn : ContDiff ℝ ∞ (fun x : V => ‖(heatScale t)⁻¹ • x‖ ^ 2) :=
    (contDiff_const.smul contDiff_id).norm_sq ℝ
  exact contDiff_const.mul (contDiff_const.mul ((contDiff_const.mul hn).exp))

theorem heatKernel_contDiffOn_positive_time :
    ContDiffOn ℝ ∞ (fun p : ℝ × V => heatKernel p.1 p.2) (Ioi 0 ×ˢ univ) := by
  have h₁ : ContDiffOn ℝ ∞ (fun p : ℝ × V =>
      (4 * Real.pi * p.1) ^ (-(Module.finrank ℝ V : ℝ) / 2)) (Ioi 0 ×ˢ univ) := by
    apply ContDiffOn.rpow_const_of_ne (by fun_prop)
    intro p hp
    exact (mul_pos (mul_pos (by norm_num) Real.pi_pos) hp.1).ne'
  have h₂ : ContDiffOn ℝ ∞ (fun p : ℝ × V =>
      Real.exp (-‖p.2‖ ^ 2 / (4 * p.1))) (Ioi 0 ×ˢ univ) := by
    apply ContDiffOn.exp
    apply ContDiffOn.div (((contDiff_snd.norm_sq ℝ).neg).contDiffOn) (by fun_prop)
    intro p hp
    exact (mul_pos (by norm_num) hp.1).ne'
  exact (h₁.mul h₂).congr (fun p hp => heatKernel_eq_rpow hp.1 p.2)

variable [FiniteDimensional ℝ V]

private theorem heatKernel_laplacian_eq_heatDt {t : ℝ} (ht : 0 < t) (x : V) :
    laplacian (LeviCivita (euclideanMetric (E := V))) (euclideanMetric (E := V))
      (heatKernel t) x = heatDt t x := by
  classical
  let B := stdOrthonormalBasis ℝ V
  have hB : ∀ i j, (euclideanMetric (E := V)).inner x (B.toBasis i) (B.toBasis j) =
      if i = j then 1 else 0 := fun i j => B.inner_eq_ite i j
  rw [laplacian_eq_sum_hessFun _ _ (heatKernel_contDiff_space t).contMDiff x B.toBasis hB,
    heatDt_eq_trace ht x]
  apply Finset.sum_congr rfl
  intro i _
  change hessFun (euclideanMetric (E := V)) (heatKernel t) x (B i) (B i) =
    heatD2 t (B i) (B i) x
  rw [hessFun_euclidean_eq_fderiv_fderiv (heatKernel_contDiff_space t)]
  have hd : fderiv ℝ (heatKernel (V := V) t) = heatD1Map t :=
    funext (fun y => (heatKernel_hasFDeriv y).fderiv)
  rw [hd, (heatD1Map_hasFDeriv t x).fderiv, heatD2CurriedMap_apply]

theorem heatKernel_intrinsic_heat_equation {t : ℝ} (ht : 0 < t) (x : V) :
    HasDerivAt (fun s => heatKernel s x)
      (laplacian (LeviCivita (euclideanMetric (E := V))) (euclideanMetric (E := V))
        (heatKernel t) x) t := by
  rw [heatKernel_laplacian_eq_heatDt ht x]
  rcases subsingleton_or_nontrivial V with hV | hV
  · have hx : x = 0 := Subsingleton.elim _ _
    have hz : Module.finrank ℝ V = 0 := Module.finrank_zero_of_subsingleton
    subst x
    simpa [heatKernel, heatDt, hz, baseHeat, baseHeatMass] using hasDerivAt_const t (1 : ℝ)
  · exact heatKernel_time ht x

end DifferentialGeometry.Analysis.Parabolic.Euclidean
