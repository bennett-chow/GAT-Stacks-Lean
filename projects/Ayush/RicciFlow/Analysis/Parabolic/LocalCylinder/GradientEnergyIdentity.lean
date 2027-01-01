/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.OperatorLinear
import RicciFlow.Analysis.Parabolic.LocalCylinder.DifferentiatedEquation
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # The actual first-gradient energy equation in fixed coordinates -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Exact equation for the squared norm of the actual spatial derivative.
Every coefficient-gradient, drift-gradient and potential-gradient term remains
visible. No time derivatives of coefficients or future extension are used. -/
theorem cylinderOperator_gradient_norm_sq
    {a b t : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (potential : ℝ → E → ℝ) (u : ℝ → E → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (ht : t ∈ Icc a b) {x : E} (hx : x ∈ U)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A t y i j) x)
    (hB : DifferentiableAt ℝ (drift t) x)
    (hpotential : DifferentiableAt ℝ (potential t) x)
    (heq : ∀ y ∈ U, cylinderOperator a b e A drift u t y = potential t y * u t y) :
    cylinderOperator a b e A drift (fun s y => ‖fderiv ℝ (u s) y‖ ^ 2) t x =
      2 * (∑ k, fderiv ℝ (u t) x (e k) *
        (potential t x * fderiv ℝ (u t) x (e k) +
          u t x * fderiv ℝ (potential t) x (e k) +
          (∑ i, ∑ j, fderiv ℝ (fun y => A t y i j) x (e k) *
            fderiv ℝ (fderiv ℝ (u t)) x (e i) (e j)) +
          fderiv ℝ (u t) x (fderiv ℝ (drift t) x (e k)))) -
      2 * ∑ k, ∑ i, ∑ j, A t x i j *
        fderiv ℝ (fderiv ℝ (u t)) x (e i) (e k) *
        fderiv ℝ (fderiv ℝ (u t)) x (e j) (e k) := by
  have hJ := uniqueDiffOn_Icc hab
  have hacc : Icc a b ⊆ closure (interior (Icc a b)) := by
    rw [interior_Icc, closure_Ioo hab.ne]
  have hslice : ContDiffOn ℝ ∞ (u t) U :=
    hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨ht, hy⟩)
  have hf : ContDiffAt ℝ 3 (u t) x :=
    (hslice.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hd (k : ι) : ContDiffAt ℝ 2 (fun y => fderiv ℝ (u t) y (e k)) x :=
    (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hdt (k : ι) : DifferentiableWithinAt ℝ
      (fun s => fderiv ℝ (u s) x (e k)) (Icc a b) t :=
    (hasDerivWithinAt_spatial_directional hJ hacc hU hu ht hx (e k)).differentiableWithinAt
  have henergy : (fun s y => ‖fderiv ℝ (u s) y‖ ^ 2) =
      (fun s y => ∑ k, fderiv ℝ (u s) y (e k) ^ 2) := by
    funext s y
    exact e.norm_dual _
  rw [henergy, cylinderOperator_sum a b e A drift
    (fun k s y => fderiv ℝ (u s) y (e k) ^ 2) t x
    (fun k => (hdt k).pow 2) (fun k => (hd k).pow 2)]
  have hsq (k : ι) := cylinderOperator_sq a b e A drift
    (fun s y => fderiv ℝ (u s) y (e k)) t x (hdt k) (hd k)
  have he (k : ι) := cylinderOperator_directional_of_equation hab hU e A drift
    potential u hu ht hx hA hB hpotential heq (e k)
  simp_rw [hsq, he, fderiv_directional_apply (hf.of_le (by norm_num))]
  simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  apply congrArg₂ (fun a b : ℝ => a - b)
  · apply Finset.sum_congr rfl
    intro k hk
    ring
  · rfl

end RicciFlow.Analysis.Parabolic.LocalCylinder
