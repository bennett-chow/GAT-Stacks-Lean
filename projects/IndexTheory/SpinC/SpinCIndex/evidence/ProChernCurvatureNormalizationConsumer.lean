import IndexTheory.Index.SpinCurvature4
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pointwise normalization of the SAME determinant curvature and a supplied
real Chern representative. This does not construct the global representative,
prove its relation to the determinant connection, or identify integral c1. -/

noncomputable section
open IndexTheory.Index IndexTheory.Index.Spin4
namespace IndexTheory.SpinCIndex.ProChernCurvatureNormalizationConsumer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The exact unsquared convention c=iF/(2*pi), written without a division,
gives the coefficient c wedge c / 8. The input is a relation between the SAME
forms, never an index or a heat-coefficient formula. -/
theorem normalizedDeterminantCurvature_wedge
    (F : V [⋀^Fin 2]→L[ℝ] ℂ) (c : V [⋀^Fin 2]→L[ℝ] ℝ)
    (hF : ∀ w : Fin 2 → V,
      F w = -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) * (c w : ℂ))
    (v : Fin 4 → V) :
    -(ContinuousAlternatingMap.wedgeProduct F F (ContinuousLinearMap.mul ℝ ℂ) v).re /
        (32 * Real.pi^2) =
      ContinuousAlternatingMap.wedgeProduct c c (ContinuousLinearMap.mul ℝ ℝ) v / 8 := by
  rw [TwoFormWedge4.wedge_apply, TwoFormWedge4.wedge_apply]
  simp only [hF, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  field_simp
  ring

#check @normalizedDeterminantCurvature_wedge
#print axioms normalizedDeterminantCurvature_wedge
end IndexTheory.SpinCIndex.ProChernCurvatureNormalizationConsumer
