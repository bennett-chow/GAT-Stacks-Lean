import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
open scoped ContDiff
namespace IndexTheory.Index.QuadraticBilinearCalculus
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (B : X →L[ℝ] (X →L[ℝ] Z))

/-- The diagonal of a genuine bounded real bilinear map is smooth. -/
theorem contDiff_diagonal : ContDiff ℝ ∞ (fun x => B x x) :=
  B.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)

/-- Symmetry gives the actual derivative, with its factor two. -/
theorem hasFDerivAt_diagonal (hB : ∀ x y, B x y = B y x) (x : X) :
    HasFDerivAt (fun y => B y y) ((2 : ℝ) • B x) x := by
  convert B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x) using 1
  · rfl
  · ext y
    change (2 : ℝ) • B x y = B x y + B y x
    rw [hB y x, two_smul]

/-- Exact quadratic Taylor remainder on the original normed spaces. -/
theorem remainder (hB : ∀ x y, B x y = B y x) (x h : X) :
    B (x+h) (x+h) - B x x - (2 : ℝ) • B x h = B h h := by
  simp only [map_add, add_apply]
  rw [hB h x, two_smul]
  abel

/-- A bilinear operator bound, without a product-integrability premise. -/
theorem norm_bilinear_le (x y : X) : ‖B x y‖ ≤ ‖B‖ * ‖x‖ * ‖y‖ :=
  ((B x).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg y))

/-- Quadratic error is controlled in the same output norm. -/
theorem norm_remainder_le (hB : ∀ x y, B x y = B y x) (x h : X) :
    ‖B (x+h) (x+h) - B x x - (2 : ℝ) • B x h‖ ≤ ‖B‖ * ‖h‖ * ‖h‖ := by
  rw [remainder B hB]
  exact norm_bilinear_le B h h

/-- The local Lipschitz constant uses the two actual input norms. -/
theorem norm_difference_le (x y : X) :
    ‖B x x - B y y‖ ≤ ‖B‖ * (‖x‖ + ‖y‖) * ‖x-y‖ := by
  have hid : B x x - B y y = B x (x-y) + B (x-y) y := by
    simp only [map_sub, sub_apply]
    abel
  rw [hid]
  calc
    ‖B x (x-y) + B (x-y) y‖ ≤ ‖B x (x-y)‖ + ‖B (x-y) y‖ := norm_add_le _ _
    _ ≤ ‖B‖ * ‖x‖ * ‖x-y‖ + ‖B‖ * ‖x-y‖ * ‖y‖ :=
      add_le_add (norm_bilinear_le B x (x-y)) (norm_bilinear_le B (x-y) y)
    _ = ‖B‖ * (‖x‖ + ‖y‖) * ‖x-y‖ := by ring

end IndexTheory.Index.QuadraticBilinearCalculus
