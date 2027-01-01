import RicciFlow.Geometry.Metric.EuclideanCone.RoundProduct
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Group.AddCircle

/-! The genuine length circle of circumference 2π is the angular unit circle. -/
noncomputable section
open InnerProductGeometry Metric
namespace Metric.AngularSphere

/-- Linear Euclidean isometries induce isometries for angular distance on unit spheres. -/
def congrLinearIsometry {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : E ≃ₗᵢ[ℝ] F) :
    AngularSphere E ≃ᵢ AngularSphere F where
  toFun x := ⟨L x.val, (L.norm_map _).trans x.norm_val⟩
  invFun y := ⟨L.symm y.val, (L.symm.norm_map _).trans y.norm_val⟩
  left_inv x := AngularSphere.ext (L.symm_apply_apply x.val)
  right_inv y := AngularSphere.ext (L.apply_symm_apply y.val)
  isometry_toFun := Isometry.of_dist_eq fun x y => L.toLinearIsometry.angle_map x.val y.val

private theorem norm_angle_eq_abs_toReal (x : Real.Angle) : ‖x‖ = |x.toReal| := by
  calc
    ‖x‖ = ‖(x.toReal : Real.Angle)‖ := by rw [Real.Angle.coe_toReal]
    _ = _ := (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').2 (by
      rw [abs_of_pos Real.two_pi_pos]
      linarith [Real.Angle.abs_toReal_le_pi x])

/-- The quotient arc metric, transported by the complex exponential, equals the
angle between the two unit complex vectors. -/
def roundCircleComplexIsometry : AddCircle (2 * Real.pi) ≃ᵢ AngularSphere ℂ where
  toFun x := ⟨(Real.Angle.toCircle x), Circle.norm_coe _⟩
  invFun x := AddCircle.homeomorphCircle'.symm
    ⟨x.val, mem_sphere_zero_iff_norm.mpr x.norm_val⟩
  left_inv x := AddCircle.homeomorphCircle'.symm_apply_apply x
  right_inv x := AngularSphere.ext (congrArg (fun z : Circle => (z : ℂ))
    (AddCircle.homeomorphCircle'.apply_symm_apply _))
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    change angle ((Real.Angle.toCircle x) : ℂ) ((Real.Angle.toCircle y) : ℂ) = dist x y
    rw [Complex.angle_eq_abs_arg (Circle.coe_ne_zero _) (Circle.coe_ne_zero _), dist_eq_norm]
    rw [show ‖x-y‖ = |Real.Angle.toReal (x-y)| from norm_angle_eq_abs_toReal (x-y)]
    congr 1
    apply Complex.arg_coe_angle_eq_iff_eq_toReal.mp
    have hd (a b : Real.Angle) : (a-b).toCircle = a.toCircle / b.toCircle := by
      rw [sub_eq_add_neg, Real.Angle.toCircle_add, Real.Angle.toCircle_neg, div_eq_mul_inv]
    exact (Complex.arg_coe_angle_eq_iff_eq_toReal.mpr (by
      rw [← Circle.coe_div, ← hd x y]
      exact Complex.arg_coe_angle_eq_iff_eq_toReal.mp (Real.Angle.arg_toCircle _)))

/-- The link of the ordinary Euclidean surface cone, with its intrinsic length distance. -/
def roundCircleIsometry :
    AddCircle (2 * Real.pi) ≃ᵢ AngularSphere (EuclideanSpace ℝ (Fin 2)) :=
  roundCircleComplexIsometry.trans (congrLinearIsometry Complex.orthonormalBasisOneI.repr)

end Metric.AngularSphere

namespace Metric.SplitCone

/-- A split surface cone of angle 2π is Euclidean, taking the specified vertex to zero. -/
theorem exists_isometry_of_two_pi {n : ℕ} (hn : 2 ≤ n) :
    ∃ e : SplitCone (n-2) (AddCircle (2 * Real.pi)) ≃ᵢ EuclideanSpace ℝ (Fin n),
      e vertex = 0 := by
  have h (m : ℕ) (hm : (n-2)+2 = m) :
      ∃ e : SplitCone (n-2) (AddCircle (2 * Real.pi)) ≃ᵢ EuclideanSpace ℝ (Fin m),
        e vertex = 0 := by
    subst m
    exact ⟨isometryEquivEuclideanOfRound _ 2 AngularSphere.roundCircleIsometry,
      isometryEquivEuclideanOfRound_vertex ..⟩
  exact h n (by omega)

end Metric.SplitCone
