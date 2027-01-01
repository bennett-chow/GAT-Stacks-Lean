/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeBaireDerivatives
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Mixed spatial derivatives on a closed finite-difference set -/
noncomputable section
open Set
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The scalar second derivative along an affine line evaluates the Hessian twice
on the direction of the line. -/
theorem affine_line_second_derivative {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    deriv (deriv (fun h : ℝ => f (x + h • v))) 0 =
      fderiv ℝ (fderiv ℝ f) x v v := by
  have hline : deriv (fun h : ℝ => f (x + h • v)) =
      fun h => iteratedFDeriv ℝ 1 f (x + h • v) (fun _ => v) := by
    funext h
    rw [iteratedFDeriv_one_apply]
    exact ((hf.differentiable (by norm_num)).differentiableAt).deriv_comp_add_smul
  rw [hline]
  have h := (hf.contDiffAt (x := x + (0:ℝ) • v)).deriv_fderiv_add_smul
    (n := 1) (x := x) (y := v) (t := 0)
  simpa only [Nat.reduceAdd,zero_smul,add_zero,iteratedFDeriv_two_apply] using h

/-- The same integer from the closed difference set controls every mixed Hessian
entry in unit directions. Polarization uses the symmetry of the true spatial Hessian. -/
theorem regularityTimeDifferenceBoundSet_mixed_fderiv_le
    {T : Type*} {u : T → E → ℝ} {K : Set E} {m : ℕ} {t : T}
    (ht : t ∈ regularityTimeDifferenceBoundSet u K m) (hu : ContDiff ℝ (⊤ : ℕ∞) (u t))
    {x : E} (hx : x ∈ interior K) (v w : E) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |fderiv ℝ (fderiv ℝ (u t)) x v w| ≤ 3*m := by
  let H := fderiv ℝ (fderiv ℝ (u t)) x
  have h₂ : ContDiff ℝ 2 (u t) := hu.of_le (by simp)
  have hdiag (z : E) : |H z z| ≤ m*‖z‖^2 := by
    rw [show H z z = deriv (deriv (fun h : ℝ => u t (x + h • z))) 0 from
      (affine_line_second_derivative h₂ x z).symm]
    exact regularityTimeDifferenceBoundSet_second_directional_le ht hu hx z
  have hsum : ‖v+w‖ ≤ 2 := (norm_add_le v w).trans (by linarith)
  have hsym : H w v = H v w := hu.contDiffAt.isSymmSndFDerivAt (by simp) w v
  have he : H (v+w) (v+w) = H v v + H w w + 2*H v w := by
    simp only [map_add, add_apply, hsym]
    ring
  have hv' := (hdiag v).trans <| mul_le_mul_of_nonneg_left
    (show ‖v‖^2 ≤ 1 by nlinarith [norm_nonneg v]) (Nat.cast_nonneg m)
  have hw' := (hdiag w).trans <| mul_le_mul_of_nonneg_left
    (show ‖w‖^2 ≤ 1 by nlinarith [norm_nonneg w]) (Nat.cast_nonneg m)
  have hsum' := (hdiag (v+w)).trans <| mul_le_mul_of_nonneg_left
    (show ‖v+w‖^2 ≤ 4 by nlinarith [norm_nonneg (v+w)]) (Nat.cast_nonneg m)
  change |H v w| ≤ _
  rw [he] at hsum'
  rcases abs_le.mp hsum' with ⟨hlo,hhi⟩
  rcases abs_le.mp hv' with ⟨hvl,hvu⟩
  rcases abs_le.mp hw' with ⟨hwl,hwu⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end RicciFlow.VolumeDichotomy
