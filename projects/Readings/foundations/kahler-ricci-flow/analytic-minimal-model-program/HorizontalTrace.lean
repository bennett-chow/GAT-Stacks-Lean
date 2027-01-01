/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ChainTrace
import RicciFlow.Analysis.Elliptic.DiskMeanValue
import Mathlib.Analysis.Normed.Module.Dual

/-! # Pull a spatial Hessian back to a holomorphic disk

The disk is smooth on the parameter plane and satisfies
Cauchy–Riemann near the closed unit disk. Its derivative can vanish.
-/

open Filter MeasureTheory
open scoped ContDiff Topology

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The global smooth representative need only be holomorphic near the closed disk. -/
def IsChartDisk (J : E →L[ℝ] E) (γ : ℂ → E) : Prop :=
  ContDiff ℝ ∞ γ ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
    ∀ᶠ w in 𝓝 z, fderiv ℝ γ w I = J (fderiv ℝ γ w 1)

variable {J : E →L[ℝ] E} {γ : ℂ → E}

/-- Evaluate a quarter Laplacian using just the first derivative of the disk. -/
theorem IsChartDisk.trace (h : IsChartDisk J γ) (sq : ∀ v, J (J v) = -v)
    {F : E → ℝ} (hf : ContDiff ℝ ∞ F) {z : ℂ} (hz : ‖z‖ < 1) :
    let v := fderiv ℝ γ z 1
    let H := fderiv ℝ (fderiv ℝ F) (γ z)
    diskLevi (F ∘ γ) z = (H v v + H (J v) (J v)) / 4 := by
  have line (d : ℂ) :
      deriv (deriv (fun t : ℝ => (F ∘ γ) (z + t * d))) 0 =
        fderiv ℝ (fderiv ℝ (F ∘ γ)) z d d := Real.line_second_eq_hessian (hf.comp h.1) _ _
  have one := line 1
  simp only [mul_one] at one
  have cr := h.2 z hz.le
  have harm := harmonic_of_cauchy_riemann h.1 sq cr
  dsimp only
  rw [diskLevi, one, line I, Real.second_composite h.1 hf, Real.second_composite h.1 hf,
    harm, cr.self_of_nhds, map_neg]
  ring

/-- The scalar test for a continuous real linear functional is harmonic. -/
theorem IsChartDisk.linear (h : IsChartDisk J γ) (sq : ∀ v, J (J v) = -v)
    (L : E →L[ℝ] ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    diskLevi (L ∘ γ) z = 0 := by
  rw [h.trace sq L.contDiff hz]
  have f : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
  rw [f]
  simp

/-- Take the mean after applying each continuous linear functional.
Separation gives the barycenter identity in the coordinate space itself. -/
theorem IsChartDisk.barycenter [CompleteSpace E] (h : IsChartDisk J γ)
    (sq : ∀ v, J (J v) = -v)
    (ν : Measure Circle) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant] :
    (∫ i : Circle, γ i ∂ν) = γ 0 := by
  have c : Continuous (fun i : Circle => γ i) := h.1.continuous.comp continuous_subtype_val
  have hi : Integrable (fun i : Circle => γ i) ν :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply sub_eq_zero.mp
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro L
  rw [map_sub, ← L.integral_comp_comm hi, sub_eq_zero]
  exact mean_of_diskLevi_zero (L.contDiff.comp h.1) (fun _ hz => h.linear sq L hz) ν

end Complex
