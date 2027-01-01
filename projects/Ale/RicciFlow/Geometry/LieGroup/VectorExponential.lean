/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.VectorGroup
import Mathlib.Algebra.Group.TypeTags.Hom

/-! # Actual exponential and homomorphisms of vector groups

For a vector group the constructed group exponential is the identity in vector
coordinates. Continuous linear maps give actual smooth homomorphisms, with
their actual identity differential equal to the original linear map.
-/

noncomputable section
open scoped Manifold ContDiff
open LieGroup

namespace Multiplicative
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous linear map gives an actual smooth homomorphism of vector groups. -/
def linearGroupHom (A : E →L[ℝ] F) : Multiplicative E →* Multiplicative F :=
  AddMonoidHom.toMultiplicative A.toLinearMap.toAddMonoidHom

@[simp] theorem linearGroupHom_apply (A : E →L[ℝ] F) (x : Multiplicative E) :
    (linearGroupHom A x).toAdd = A x.toAdd := rfl

theorem contMDiff_linearGroupHom (A : E →L[ℝ] F) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (linearGroupHom A) :=
  A.contDiff.contMDiff

/-- The actual differential of a linear homomorphism is the original map. -/
theorem homTangentMap_linearGroupHom (A : E →L[ℝ] F) :
    homTangentMap (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) (linearGroupHom A) = A := by
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) A (0 : E) = A
  exact A.hasFDerivAt.hasMFDerivAt.mfderiv

set_option backward.isDefEq.respectTransparency false in
/-- Actual invariant vector fields on a vector group are constant in vector
coordinates. -/
theorem mulInvariantVectorField_eq (v : E) (x : Multiplicative E) :
    mulInvariantVectorField (I := 𝓘(ℝ, E))
      (G := Multiplicative E) v x = v := by
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : E => x.toAdd + y) (0 : E)) v = v
  exact congrArg (fun T => T v)
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : E)).const_add x.toAdd).hasMFDerivAt.mfderiv

variable [CompleteSpace E]

/-- The actual one-parameter subgroup in a vector group is scalar multiplication. -/
theorem oneParameterCurve_eq (v : E) (t : ℝ) :
    oneParameterCurve (I := 𝓘(ℝ, E)) (G := Multiplicative E) v t = ofAdd (t • v) := by
  have hγ : IsMIntegralCurve (fun s : ℝ => (ofAdd (s • v) : Multiplicative E))
      (mulInvariantVectorField (I := 𝓘(ℝ, E)) v) := by
    intro s
    rw [mulInvariantVectorField_eq]
    simpa only [id_eq, one_smul, ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] using!
      ((hasDerivAt_id s).smul_const v).hasFDerivAt.hasMFDerivAt
  exact (congrFun (eq_oneParameterCurve hγ (by simp)) t).symm

/-- The actual group exponential of a vector group is the identity in vector
coordinates. -/
theorem exp_eq (v : E) :
    LieGroup.exp (I := 𝓘(ℝ, E)) (G := Multiplicative E) v = ofAdd v := by
  simpa only [LieGroup.exp, one_smul] using oneParameterCurve_eq v 1

end Multiplicative
