import IndexTheory.Index.FirstOrderGraphMollification
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linter
import Mathlib.Tactic.Module
noncomputable section
namespace IndexTheory.Index.ReciprocalFirstOrder
open FirstOrderGraphMollification
open scoped BigOperators
variable {E F G κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [Fintype κ]

/-- Literal first-order product rule for a real scalar and a differentiable vector field. -/
theorem firstOrder_smul (a : κ → E → F →L[ℝ] G) (b : E → F →L[ℝ] G)
    (v : κ → E) {c : E → ℝ} {f : E → F} {y : E}
    (hc : DifferentiableAt ℝ c y) (hf : DifferentiableAt ℝ f y) :
    firstOrder a b v (fun z => c z • f z) y =
      c y • firstOrder a b v f y + ∑ j, fderiv ℝ c y (v j) • a j y (f y) := by
  simp only [firstOrder, fderiv_fun_smul hc hf, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum]
  abel

/-- The inverse rule in an ordinary real scalar direction, with its true nonzero premise. -/
theorem fderiv_reciprocal_apply {c : E → ℝ} {y : E}
    (hc : DifferentiableAt ℝ c y) (hne : c y ≠ 0) (v : E) :
    fderiv ℝ (fun z => (c z)⁻¹) y v = -((c y)⁻¹ * (c y)⁻¹) * fderiv ℝ c y v := by
  have hd := (hasFDerivAt_inv hne).comp y hc.hasFDerivAt
  change HasFDerivAt (fun z => (c z)⁻¹) _ y at hd
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  rw [← inv_pow]
  ring

/-- Actual reciprocal cancellation once the separately identified correction is
written with the principal coefficients. The zeroth-order potential is retained. -/
theorem reciprocal_cancellation (a : κ → E → F →L[ℝ] G) (b V : E → F →L[ℝ] G)
    (v : κ → E) {c : E → ℝ} {f : E → F} {y : E} (s : G)
    (hc : DifferentiableAt ℝ c y) (hf : DifferentiableAt ℝ f y) (hne : c y ≠ 0)
    (hs : s = ∑ j, a j y (fderiv ℝ c y (v j) • ((c y)⁻¹ • f y)))
    (heq : firstOrder a b v f y - s + V y (f y) = 0) :
    firstOrder a b v (fun z => (c z)⁻¹ • f z) y +
      V y ((c y)⁻¹ • f y) = 0 := by
  have hsum : (∑ j, fderiv ℝ (fun z => (c z)⁻¹) y (v j) • a j y (f y)) =
      -(c y)⁻¹ • s := by
    rw [hs, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_reciprocal_apply hc hne]
    simp only [map_smul, smul_smul]
    congr 1
    ring
  rw [firstOrder_smul a b v (c := fun z => (c z)⁻¹) (hc.inv hne) hf, hsum, map_smul]
  have h : firstOrder a b v f y + V y (f y) = s := by
    exact sub_eq_zero.mp (by simpa only [sub_add_eq_add_sub] using heq)
  calc
    _ = (c y)⁻¹ • (firstOrder a b v f y + V y (f y) - s) := by module
    _ = 0 := by rw [h, sub_self, smul_zero]

end IndexTheory.Index.ReciprocalFirstOrder
#lint- only unusedArguments simpNF synTaut
