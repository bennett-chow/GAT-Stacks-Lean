import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-! Exact original coefficient-map producer slices; source-only stage, not compiled. -/

noncomputable section
namespace IndexTheory.DeRham
/-- Descent of a linear map along a surjective linear map whose kernel it kills. -/
def descSurjective {A B C : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] (q : A →ₗ[ℝ] B) (hq : Function.Surjective q)
    (f : A →ₗ[ℝ] C) (h : ∀ a, q a = 0 → f a = 0) : B →ₗ[ℝ] C :=
  ((LinearMap.ker q).liftQ f fun a ha =>
    LinearMap.mem_ker.mpr (h a (LinearMap.mem_ker.mp ha))).comp
      (q.quotKerEquivOfSurjective hq).symm.toLinearMap

theorem descSurjective_apply {A B C : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] [AddCommGroup C] [Module ℝ C] (q : A →ₗ[ℝ] B) (hq : Function.Surjective q)
    (f : A →ₗ[ℝ] C) (h : ∀ a, q a = 0 → f a = 0) (a : A) :
    descSurjective q hq f h (q a) = f a := by
  have h1 : (q.quotKerEquivOfSurjective hq).symm (q a) = Submodule.Quotient.mk a := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [descSurjective, LinearMap.comp_apply, LinearEquiv.coe_coe, h1, Submodule.liftQ_apply]

end IndexTheory.DeRham
