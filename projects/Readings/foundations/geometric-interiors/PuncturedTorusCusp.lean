/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! # An explicit complete cusp on the once-punctured torus

Opposite sides of the ideal quadrilateral with vertices −1,0,1,∞
are paired by two integral hyperbolic isometries. Their commutator
returns to the chosen ideal vertex ∞ by translation through six.
We check this on the actual upper half-plane and compute the
curvature-normalized area and the metric on the product cusp.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped MatrixGroups UpperHalfPlane
namespace RicciFlow.Geometrization.PuncturedTorusCusp

/-- Glue the edge from −1 to 0 to the edge from infinity to 1. -/
def sideA : SL(2, ℤ) := ⟨!![2,1;1,1], by norm_num [Matrix.det_fin_two]⟩
/-- Glue the edge from 0 to 1 to the edge from −1 to infinity. -/
def sideB : SL(2, ℤ) := ⟨!![2,-1;-1,1], by norm_num [Matrix.det_fin_two]⟩

/-- The successive copies to the right of the initial quadrilateral are
A, AB, ABA⁻¹, and finally the next translate of the initial copy. -/
-- BEGIN READER corner_word
theorem corner_word :
    (sideA * sideB).val = !![3,-1;1,0] ∧
    (sideA * sideB * sideA⁻¹).val = !![4,-5;1,-1] ∧
    (sideA * sideB * sideA⁻¹ * sideB⁻¹).val = !![-1,-6;0,-1] := by
  let a : Matrix (Fin 2) (Fin 2) ℤ := !![2,1;1,1]
  let b : Matrix (Fin 2) (Fin 2) ℤ := !![2,-1;-1,1]
  change a * b = _ ∧ a * b * a.adjugate = _ ∧ a * b * a.adjugate * b.adjugate = _
  dsimp only [a, b]
  rw [Matrix.adjugate_fin_two_of, Matrix.adjugate_fin_two_of]
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
-- END READER corner_word

/-- The corner word acts on every actual upper half-plane point by
translation. In particular its horocycle is based at infinity. -/
-- BEGIN READER cusp_translation
theorem cusp_translation (z : ℍ) :
    (↑((sideA * sideB * sideA⁻¹ * sideB⁻¹) • z) : ℂ) = (z : ℂ) + 6 := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  change (((algebraMap ℤ ℝ ((sideA * sideB * sideA⁻¹ * sideB⁻¹).val 0 0) : ℂ) * z +
      (algebraMap ℤ ℝ ((sideA * sideB * sideA⁻¹ * sideB⁻¹).val 0 1) : ℂ)) /
      ((algebraMap ℤ ℝ ((sideA * sideB * sideA⁻¹ * sideB⁻¹).val 1 0) : ℂ) * z +
      (algebraMap ℤ ℝ ((sideA * sideB * sideA⁻¹ * sideB⁻¹).val 1 1) : ℂ))) = _
  rw [corner_word.2.2]
  norm_num
  ring
-- END READER cusp_translation

/-- The ambient hyperbolic distance is the chord measurement. The
horocyclic arc itself has length 6 / z.im in this normalization. -/
-- BEGIN READER horocycle_displacement
theorem horocycle_displacement (z : ℍ) :
    Real.cosh (dist z ((sideA * sideB * sideA⁻¹ * sideB⁻¹) • z)) =
      1 + 18 / z.im ^ 2 := by
  have same := congrArg Complex.im (cusp_translation z)
  have him : ((sideA * sideB * sideA⁻¹ * sideB⁻¹) • z).im = z.im := by simpa using same
  rw [UpperHalfPlane.cosh_dist, him, cusp_translation, dist_eq_norm]
  have hz : (z : ℂ) - ((z : ℂ) + 6) = -6 := by ring
  rw [hz]
  norm_num
  field_simp [z.im_ne_zero]
  ring
-- END READER horocycle_displacement

/-- After x=(1−cos(t))/2 the positive lower height and the horizontal
Jacobian of one ideal triangle are both sin(t)/2. The hyperbolic area
in these coordinates is an actual iterated improper integral. -/
-- BEGIN READER ideal_triangle_area
theorem ideal_triangle_area :
    (∫ t : ℝ in Ioo 0 Real.pi, ∫ y : ℝ in Ioi (Real.sin t / 2),
      (Real.sin t / 2) * y ^ (-2 : ℝ)) = Real.pi := by
  calc
    _ = ∫ _t : ℝ in Ioo 0 Real.pi, (1 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have h : 0 < Real.sin t / 2 := half_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
      change (∫ y : ℝ in Ioi (Real.sin t / 2), Real.sin t / 2 * y ^ (-2 : ℝ)) = 1
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) h]
      norm_num [Real.rpow_neg_one]
      field_simp [(Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne']
    _ = _ := by simp [Real.volume_real_Ioo_of_le Real.pi_pos.le]
-- END READER ideal_triangle_area

/-- A point in the chosen product cusp, viewed in its hyperbolic
universal base. One unit of u is the full period six. -/
def cuspPoint (Y : ℝ) (hY : 0 < Y) (s u : ℝ) : ℍ :=
  ⟨⟨-1 + 6 * u, Y * Real.exp s⟩, mul_pos hY (Real.exp_pos s)⟩

/-- Tangent speed in the actual product covering coordinates:
the upper half-plane has line element |dz|/im z, and the circle
height upstairs is measured in ordinary Euclidean length units. -/
-- BEGIN READER product_cusp_speed
theorem product_cusp_speed {Y L : ℝ} (hY : 0 < Y) {s u θ : ℝ → ℝ} {t a b c : ℝ}
    (hs : HasDerivAt s a t) (hu : HasDerivAt u b t) (hθ : HasDerivAt θ c t) :
    let H := Y * Real.exp (s t)
    let v : ℂ := ⟨6*b, H*a⟩
    HasDerivAt (fun r => ((cuspPoint Y hY (s r) (u r) : ℂ), L * θ r)) (v, L*c) t ∧
      Complex.normSq v / (cuspPoint Y hY (s t) (u t)).im ^ 2 + (L*c)^2 =
        a^2 + (6/H*b)^2 + (L*c)^2 := by
  have dx : HasDerivAt (fun r => -1 + 6 * u r) (6*b) t := (hu.const_mul 6).const_add (-1)
  have dy : HasDerivAt (fun r => Y * Real.exp (s r)) (Y * Real.exp (s t) * a) t := by
    simpa only [mul_assoc] using (hs.exp.const_mul Y)
  constructor
  · apply HasDerivAt.prodMk _ (hθ.const_mul L)
    change HasDerivAt (fun r => (⟨-1 + 6*u r, Y * Real.exp (s r)⟩ : ℂ))
      (⟨6*b, Y*Real.exp (s t)*a⟩ : ℂ) t
    have deriv : HasDerivAt (fun r => ((-1 + 6*u r : ℝ) : ℂ) +
        ((Y * Real.exp (s r) : ℝ) : ℂ) * Complex.I)
        (((6*b : ℝ) : ℂ) + ((Y * Real.exp (s t) * a : ℝ) : ℂ) * Complex.I) t :=
      dx.ofReal_comp.add (dy.ofReal_comp.mul_const Complex.I)
    simpa only [← Complex.mk_eq_add_mul_I] using deriv
  · dsimp [cuspPoint, Complex.normSq_apply]
    field_simp [hY.ne', (Real.exp_pos (s t)).ne']
    ring
-- END READER product_cusp_speed

end RicciFlow.Geometrization.PuncturedTorusCusp

#print axioms RicciFlow.Geometrization.PuncturedTorusCusp.corner_word
#print axioms RicciFlow.Geometrization.PuncturedTorusCusp.cusp_translation
#print axioms RicciFlow.Geometrization.PuncturedTorusCusp.horocycle_displacement
#print axioms RicciFlow.Geometrization.PuncturedTorusCusp.ideal_triangle_area
#print axioms RicciFlow.Geometrization.PuncturedTorusCusp.product_cusp_speed
