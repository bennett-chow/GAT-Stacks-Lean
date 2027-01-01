/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.AdjointDerivative
import RicciFlow.Analysis.NormedAlgebra.OneParameterExponential
import Mathlib.Algebra.Lie.AdjointAction.Basic

/-! # The actual adjoint-exponential identity

For the constructed group exponential, differentiating actual conjugation gives
the canonical tangent adjoint. The operator one-parameter uniqueness theorem
then identifies the group adjoint with the convergent operator exponential.
-/

noncomputable section
open Manifold
open scoped Manifold ContDiff

namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]

private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)
private local instance : NormedAlgebra ℚ (E →L[ℝ] E) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

/-- The canonical tangent adjoint, continuously bundled using the model norm. -/
def tangentAdjoint (v : GroupLieAlgebra I G) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    (show E →ₗ[ℝ] E from LieAlgebra.ad ℝ (GroupLieAlgebra I G) v)

omit [T2Space G] [I.Boundaryless] in
@[simp] theorem tangentAdjoint_apply (v w : GroupLieAlgebra I G) :
    tangentAdjoint v w = (show E from (⁅v, w⁆ : GroupLieAlgebra I G)) := rfl

/-- The derivative of the actual operator-valued adjoint curve is the actual
canonical tangent adjoint operator. -/
theorem hasDerivAt_adjoint_oneParameter (v : GroupLieAlgebra I G) :
    HasDerivAt (F := E →L[ℝ] E)
      (fun t => adjointContinuous (I := I) (oneParameterCurve v t)) (tangentAdjoint v) 0 := by
  let f : ℝ → E →L[ℝ] E := fun t => adjointContinuous (I := I) (oneParameterCurve v t)
  have hf : DifferentiableAt ℝ f 0 :=
    ((contMDiff_adjointContinuous.comp (contMDiff_oneParameterCurve v)).contDiff.differentiable
      (by simp)) 0
  have he : deriv f 0 = tangentAdjoint v := by
    ext w
    have hw : HasDerivAt (fun t => f t w) (deriv f 0 w) 0 := by
      simpa only [map_zero, add_zero] using
        hf.hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) w)
    exact hw.unique (hasDerivAt_adjoint_oneParameter_apply v w)
  exact he ▸ hf.hasDerivAt

set_option backward.isDefEq.respectTransparency false in
/-- The identity differential of the actual adjoint representation is the
canonical adjoint of the tangent Lie algebra. -/
theorem mfderiv_adjointContinuous_one (v : GroupLieAlgebra I G) :
    mfderiv (M' := E →L[ℝ] E) I 𝓘(ℝ, E →L[ℝ] E)
      (fun g : G => adjointContinuous (I := I) g) 1 v = tangentAdjoint v := by
  let f : G → E →L[ℝ] E := fun g => adjointContinuous (I := I) g
  have hmf := (contMDiff_adjointContinuous (I := I) (G := G)).mdifferentiableAt
    (x := oneParameterCurve v 0) (by simp)
  have hc := hmf.hasMFDerivAt.comp 0 (hasMFDerivAt_oneParameterCurve_zero v)
  have hd : HasDerivAt (F := E →L[ℝ] E) (fun t => f (oneParameterCurve v t))
      (mfderiv I 𝓘(ℝ, E →L[ℝ] E) f 1 v) 0 := by
    convert! hc.hasFDerivAt.hasDerivAt using 1
    change _ = mfderiv I 𝓘(ℝ, E →L[ℝ] E) f (oneParameterCurve v 0) ((1 : ℝ) • v)
    erw [oneParameterCurve_zero]
    rw [one_smul]
  exact hd.unique (hasDerivAt_adjoint_oneParameter v)

/-- Adjoint of the actual one-parameter subgroup equals the convergent operator
exponential of the canonical bracket operator. -/
theorem adjoint_oneParameter_eq_exp (v : GroupLieAlgebra I G) (t : ℝ) :
    adjointContinuous (I := I) (oneParameterCurve v t) =
      NormedSpace.exp (t • tangentAdjoint v) := by
  refine NormedSpace.oneParameter_eq_exp (A := E →L[ℝ] E)
    (f := fun s => adjointContinuous (I := I) (oneParameterCurve v s))
    (B := tangentAdjoint v) ?_ ?_ (hasDerivAt_adjoint_oneParameter v) t
  · rw [oneParameterCurve_zero, adjointContinuous_one]
    rfl
  · intro s t
    rw [oneParameterCurve_add, adjointContinuous_mul]
    rfl

/-- `Ad(exp(v)) = exp(ad(v))` for the actual constructed group exponential. -/
theorem adjoint_exp (v : GroupLieAlgebra I G) :
    adjointContinuous (I := I) (exp v) = NormedSpace.exp (tangentAdjoint v) := by
  simpa only [exp, one_smul] using adjoint_oneParameter_eq_exp v 1

end LieGroup
