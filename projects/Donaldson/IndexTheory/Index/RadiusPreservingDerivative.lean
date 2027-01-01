import DifferentialGeometry.Tensor.LinearAlgebra.BoundaryBlockDeterminant
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RadiusPreservingDerivative
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The derivative of the tangential output on actual horizontal inputs. -/
def tangent (A : (X × ℝ) →L[ℝ] X × ℝ) : X →L[ℝ] X :=
  (ContinuousLinearMap.fst ℝ X ℝ).comp (A.comp (ContinuousLinearMap.inl ℝ X ℝ))

/-- Differentiate the whole radius-preservation identity, not a bare boundary
restriction. This fixes the normal coefficient to exactly one. -/
theorem snd_fderiv (f : X × ℝ → X × ℝ) (p : X × ℝ)
    (hf : DifferentiableAt ℝ f p) (hr : ∀ y, (f y).2=y.2) :
    ∀ v, (fderiv ℝ f p v).2=v.2 := by
  have he : (ContinuousLinearMap.snd ℝ X ℝ : X × ℝ → ℝ) ∘ f =
      (ContinuousLinearMap.snd ℝ X ℝ : X × ℝ → ℝ) := funext hr
  have hd := (ContinuousLinearMap.snd ℝ X ℝ).hasFDerivAt.comp p hf.hasFDerivAt
  rw [he] at hd
  have h := hd.unique (ContinuousLinearMap.snd ℝ X ℝ).hasFDerivAt
  intro v
  exact congrArg (fun A : (X × ℝ) →L[ℝ] ℝ => A v) h

/-- With the actual final radius fixed, the full determinant is precisely the
tangential determinant. The internal coordinate swap is a displayed linear
conjugation and does not change any original norm, chart or boundary carrier. -/
theorem determinant_eq_tangent [FiniteDimensional ℝ X]
    (A : (X × ℝ) →L[ℝ] X × ℝ) (hr : ∀ v, (A v).2=v.2) :
    A.toLinearMap.det=(tangent A).toLinearMap.det := by
  let e := LinearEquiv.prodComm ℝ X ℝ
  let L : (ℝ × X) →ₗ[ℝ] ℝ × X :=
    e.toLinearMap.comp (A.toLinearMap.comp e.symm.toLinearMap)
  have hhorizontal : ∀ x, L (0,x)=(0,tangent A x) := by
    intro x
    apply Prod.ext
    · exact hr (x,0)
    · rfl
  have hn : (L (1,0)).1=1 := hr (0,1)
  have h := DifferentialGeometry.Analysis.det_eq_normal_mul_of_horizontal
    L (tangent A).toLinearMap hhorizontal
  rw [hn,one_mul] at h
  simpa only [L,LinearMap.det_conj] using h

theorem determinant_fderiv_eq_tangent [FiniteDimensional ℝ X]
    (f : X × ℝ → X × ℝ) (p : X × ℝ)
    (hf : DifferentiableAt ℝ f p) (hr : ∀ y, (f y).2=y.2) :
    (fderiv ℝ f p).toLinearMap.det=(tangent (fderiv ℝ f p)).toLinearMap.det :=
  determinant_eq_tangent _ (snd_fderiv f p hf hr)

end IndexTheory.Index.RadiusPreservingDerivative
#lint- only unusedArguments simpNF synTaut
