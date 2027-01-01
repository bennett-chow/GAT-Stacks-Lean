/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.AutomorphismTangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # The actual adjoint action of a smooth Lie group

The action is the derivative of conjugation at the identity. Its representation
and bracket-preservation laws follow from differentiating group automorphisms.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff

namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

omit [FiniteDimensional ℝ E] in
/-- Every actual conjugation automorphism is smooth. -/
theorem contMDiff_conj (g : G) : ContMDiff I I ∞ (MulAut.conj g) := by
  change ContMDiff I I ∞ (fun h : G => g * h * g⁻¹)
  exact (contMDiff_const.mul contMDiff_id).mul contMDiff_const

/-- The actual adjoint representation, defined by differentiating conjugation. -/
def adjointRepresentation : Representation ℝ G (GroupLieAlgebra I G) :=
  mulAutTangentRepresentation MulAut.conj (contMDiff_conj (I := I))

/-- The adjoint action as a continuous linear map. -/
def adjointContinuous (g : G) : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G :=
  homTangentMap (I := I) (I' := I) (MulAut.conj g).toMonoidHom

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
@[simp] theorem adjointContinuous_apply (g : G) (v : GroupLieAlgebra I G) :
    adjointContinuous (I := I) g v = mfderiv I I (fun h : G => g * h * g⁻¹) 1 v := rfl

omit [FiniteDimensional ℝ E] in
@[simp] theorem adjointRepresentation_apply (g : G) (v : GroupLieAlgebra I G) :
    adjointRepresentation (I := I) (G := G) g v = adjointContinuous (I := I) g v := rfl

omit [FiniteDimensional ℝ E] in
@[simp] theorem adjointContinuous_one :
    adjointContinuous (I := I) (1 : G) = ContinuousLinearMap.id ℝ _ := by
  ext v
  exact congrArg (fun f : Module.End ℝ (GroupLieAlgebra I G) => f v)
    (adjointRepresentation (I := I) (G := G)).map_one

omit [FiniteDimensional ℝ E] in
@[simp] theorem adjointContinuous_mul (g h : G) :
    adjointContinuous (I := I) (g * h) =
      (adjointContinuous (I := I) g).comp (adjointContinuous (I := I) h) := by
  ext v
  exact congrArg (fun f : Module.End ℝ (GroupLieAlgebra I G) => f v)
    ((adjointRepresentation (I := I) (G := G)).map_mul g h)

/-- Adjoint maps preserve the actual tangent Lie bracket. -/
theorem adjointContinuous_map_lie (g : G) (v w : GroupLieAlgebra I G) :
    adjointContinuous (I := I) g ⁅v, w⁆ =
      ⁅adjointContinuous (I := I) g v, adjointContinuous (I := I) g w⁆ :=
  mulAutTangentRepresentation_map_lie MulAut.conj (contMDiff_conj (I := I)) g v w

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
/-- The actual adjoint action depends smoothly on its group argument. -/
theorem contMDiff_adjointContinuous :
    ContMDiff (M' := E →L[ℝ] E) I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun g : G => (adjointContinuous (I := I) g : E →L[ℝ] E)) := by
  intro g₀
  have hc : ContMDiff (I.prod I) I ∞ (fun p : G × G => p.1 * p.2 * p.1⁻¹) :=
    (contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv
  have hd := hc.contMDiffAt.mfderiv (fun g h : G => g * h * g⁻¹)
    (fun _ : G => (1 : G)) (x₀ := g₀) contMDiffAt_const (by simp : ∞ + 1 ≤ ∞)
  have heq : inTangentCoordinates I I (fun _ : G => (1 : G))
      (fun g : G => g * 1 * g⁻¹)
      (fun g : G => mfderiv I I (fun h : G => g * h * g⁻¹) 1) g₀ =
      (fun g : G => (adjointContinuous (I := I) g : E →L[ℝ] E)) := by
    funext g
    rw [inTangentCoordinates_eq]
    · simp only [mul_one, mul_inv_cancel, adjointContinuous, homTangentMap]
      ext v
      simp only [ContinuousLinearMap.comp_apply]
      change (tangentCoordChange I (1 : G) 1 1)
        ((mfderiv I I (fun h : G => g * h * g⁻¹) 1)
          ((tangentCoordChange I (1 : G) 1 1) v)) = _
      erw [tangentCoordChange_self (mem_extChartAt_source _),
        tangentCoordChange_self (mem_extChartAt_source _)]
      rfl
    · exact mem_chart_source H (1 : G)
    · simpa only [mul_one, mul_inv_cancel] using mem_chart_source H (1 : G)
  rw [heq] at hd
  exact hd

omit [FiniteDimensional ℝ E] in
/-- The adjoint action is the actual pullback of a left-invariant field by right
translation, evaluated at the identity. -/
theorem mfderiv_mul_right_adjoint (g : G) (v : GroupLieAlgebra I G) :
    mfderiv I I (fun h : G => h * g) 1 (adjointContinuous (I := I) g v) =
      mulInvariantVectorField v g := by
  have hconj := (contMDiff_conj (I := I) g).mdifferentiableAt (x := 1) (by simp)
  have hright : MDifferentiableAt I I (fun h : G => h * g) ((MulAut.conj g) 1) :=
    (contMDiff_mul_right (I := I) (n := ∞)).mdifferentiableAt (by simp)
  have he := congrArg (fun f => f v) (mfderiv_comp (I' := I) 1 hright hconj)
  have hfun : (fun h : G => h * g) ∘ (MulAut.conj g) = (fun h : G => g * h) := by
    ext h
    simp only [Function.comp_apply, MulAut.conj_apply]
    group
  rw [hfun] at he
  change mfderiv I I (fun h : G => g * h) 1 v =
    mfderiv I I (fun h : G => h * g) ((MulAut.conj g) 1)
      (mfderiv I I (MulAut.conj g) 1 v) at he
  have h1 : (MulAut.conj g) 1 = 1 := map_one _
  rw [h1] at he
  exact he.symm

end LieGroup
