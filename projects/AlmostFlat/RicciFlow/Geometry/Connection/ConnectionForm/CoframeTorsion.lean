/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ConnectionForm.Coframe
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-! # The actual first structure equation in an orthonormal coframe

The derivative of a coframe is related to the actual torsion and existing
connection coefficients. The pinned coframe connection form has the negative
coefficient sign. No structure equation is supplied as an extra hypothesis.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

private local instance tangentNorm : ∀ x : M, NormedAddCommGroup (TangentSpace I x) :=
  fun x =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      x
private local instance tangentSeminorm : ∀ x : M, SeminormedAddCommGroup (TangentSpace I x) :=
  fun x => (tangentNorm x).toSeminormedAddCommGroup
private local instance tangentInner : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) :=
  fun x => Bundle.instInnerProductSpaceReal x

/-- The first structure equation evaluated on arbitrary differentiable vector
fields, retaining their actual Lie bracket and the actual torsion. -/
theorem coframe_torsion_identity
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (q : ∀ x : M, TangentSpace I x ≃ₗᵢ[ℝ] E) {x : M}
    (hq : ∀ w, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TangentBundle I M)) x)
    {X Y : ∀ y : M, TangentSpace I y}
    (hX : MDifferentiableAt I I.tangent (T% X) x)
    (hY : MDifferentiableAt I I.tangent (T% Y) x) :
    mvfderiv I (fun y => q y (Y y)) x (X x) -
        mvfderiv I (fun y => q y (X y)) x (Y x) -
        q x (VectorField.mlieBracket I X Y x) =
      q x (cov.torsion x (X x) (Y x)) +
        (@CovariantDerivative.coframeConnectionForm E _ _ H _ I M _ _ E _ _ _
          (TangentSpace I) _ tangentNorm tangentInner _ _ _ E _ _ H _ I M _ _ cov id q x)
          (X x) (q x (Y x)) -
        (@CovariantDerivative.coframeConnectionForm E _ _ H _ I M _ _ E _ _ _
          (TangentSpace I) _ tangentNorm tangentInner _ _ _ E _ _ H _ I M _ _ cov id q x)
          (Y x) (q x (X x)) := by
  rw [cov.torsion_apply hX hY, map_sub, map_sub,
    @CovariantDerivative.coframe_covariantDerivative E _ _ H _ I M _ _ E _ _ _
      (TangentSpace I) _ tangentNorm tangentInner _ _ _ cov q x hq Y hY (X x),
    @CovariantDerivative.coframe_covariantDerivative E _ _ H _ I M _ _ E _ _ _
      (TangentSpace I) _ tangentNorm tangentInner _ _ _ cov q x hq X hX (Y x)]
  abel

section VectorBase
variable [RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _)]

/-- The coordinate first structure equation on constant directions. The
positive coefficient convention gives `dθ = θ(T) − A ∧ θ`. -/
theorem coframeCoefficients_torsion
    (cov : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : E → Type _))
    (q : ∀ x : E, TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ] E) {x : E}
    (hq : ∀ w, ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TangentBundle 𝓘(ℝ, E) E)) x)
    (X Y : E) :
    let θ := fun y : E => (q y).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap
    let A := @CovariantDerivative.coframeCoefficients E _ _ E _ _ _
      (TangentSpace 𝓘(ℝ, E) : E → Type _) _ tangentNorm tangentInner _ _ _ cov q
    fderiv ℝ (fun y => θ y Y) x X - fderiv ℝ (fun y => θ y X) x Y =
      q x (cov.torsion x ((NormedSpace.fromTangentSpace x).symm X)
        ((NormedSpace.fromTangentSpace x).symm Y)) - A x X (θ x Y) + A x Y (θ x X) := by
  let W (v : E) (y : E) : TangentSpace 𝓘(ℝ, E) y :=
    (NormedSpace.fromTangentSpace y).symm v
  have hW (v : E) : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent (T% (W v)) x := by
    apply ContMDiffAt.mdifferentiableAt (n := 1) _ (by simp)
    exact (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const) x
  have hh := cov.coframe_torsion_identity q hq (hW X) (hW Y)
  have hbr : VectorField.mlieBracket 𝓘(ℝ, E) (W X) (W Y) x = 0 := by
    rw [← VectorField.mlieBracketWithin_univ,
      VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change VectorField.lieBracketWithin ℝ (fun _ : E => X) (fun _ : E => Y) univ x = 0
    simp [VectorField.lieBracketWithin]
  rw [hbr, map_zero, sub_zero, mvfderiv_eq_fderiv, mvfderiv_eq_fderiv] at hh
  dsimp only
  simpa only [coframeCoefficients, W, neg_apply, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, sub_neg_eq_add, ← sub_eq_add_neg,
    add_sub_assoc] using hh

end VectorBase

end CovariantDerivative
