/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.AffineDevelopment
import RicciFlow.Geometry.LieGroup.IntegrationAction
import RicciFlow.Algebra.Group.AffineCocycle

/-! # Affine holonomy from the original Lie-algebra-valued coframe

The already constructed integrated automorphisms and their actual tangent
identifications turn coframe equivariance into a genuine affine representation.
No affine equivariance or translation cocycle is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold LieGroup SemidirectProduct
open scoped Manifold ContDiff
namespace LieAlgebra.OrderedIntegration
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [cL : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := cL.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]
  [PreconnectedSpace N] {Γ : Type*} [_root_.Group Γ] [MulAction Γ N]
private local instance (s : OrderedIntegration L) :
    LieGroup s.model (minSmoothness ℝ 3) s.Group :=
  LieGroup.of_le (n := ∞) (by simp)

variable (s : OrderedIntegration L) (ρ : Representation ℝ Γ L)
  (hρ : ∀ a v w, ρ a ⁅v, w⁆ = ⁅ρ a v, ρ a w⁆)
  (F : N → s.Group) (hF : MDifferentiable J s.model F)
  (omega : ∀ x : N, TangentSpace J x →L[ℝ] L)
  (hd : ∀ x, s.tangentEquiv.toLinearEquiv.toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
    (leftTrivializedDifferential (I := s.model) (J := J) F x) = omega x)
  (hact : ∀ a : Γ, MDifferentiable J J (fun x : N => a • x))
  (htransform : ∀ (a : Γ) (x : N) (v : TangentSpace J x),
    omega (a • x) (mfderiv J J (fun y : N => a • y) x v) = ρ a (omega x v))
  (p : N)

include hF hd hact htransform

/-- The original coframe transformation law produces actual affine equivariance
for the same development and the same integrated automorphism action. -/
theorem development_affine_equivariance (a : Γ) (x : N) :
    F (a • x) =
      (F (a • p) * (s.integrateRepresentation ρ hρ a (F p))⁻¹) *
        s.integrateRepresentation ρ hρ a (F x) := by
  let e : L ≃L[ℝ] GroupLieAlgebra s.model s.Group :=
    s.tangentEquiv.toLinearEquiv.toContinuousLinearEquiv
  let eta : ∀ x : N, TangentSpace J x →L[ℝ] GroupLieAlgebra s.model s.Group :=
    fun x => e.toContinuousLinearMap.comp (omega x)
  have hde (x : N) : leftTrivializedDifferential (I := s.model) (J := J) F x = eta x := by
    ext v
    apply e.symm.injective
    change e.symm (leftTrivializedDifferential (I := s.model) (J := J) F x v) =
      e.symm (e (omega x v))
    rw [e.symm_apply_apply]
    exact congrArg (fun A : TangentSpace J x →L[ℝ] L => A v) (hd x)
  apply LieGroup.development_affine_equivariance F hF eta hde
    (fun y : N => a • y) (hact a) (s.integrateRepresentation ρ hρ a).toMonoidHom
    (s.contMDiff_integrateRepresentation ρ hρ a) _ p x
  intro y
  ext v
  change s.tangentEquiv (omega (a • y) (mfderiv J J (fun z : N => a • z) y v)) =
    homTangentMap (I := s.model) (I' := s.model)
      (s.integrateRepresentation ρ hρ a).toMonoidHom (s.tangentEquiv (omega y v))
  rw [htransform a y v, s.homTangentMap_integrateRepresentation]

/-- The genuine affine representation forced by the original coframe action.
Its target uses actual group automorphisms rather than a redundant source-group
factor, so later faithfulness assertions refer to actual affine maps. -/
def developmentAffineRepresentation :
    Γ →* s.Group ⋊[MonoidHom.id (MulAut s.Group)] MulAut s.Group :=
  affineRepresentationOfDevelopment (s.integrateRepresentation ρ hρ) F p
    (s.development_affine_equivariance ρ hρ F hF omega hd hact htransform p)

/-- The constructed representation has exactly the integrated original linear part. -/
theorem developmentAffineRepresentation_right (a : Γ) :
    (s.developmentAffineRepresentation ρ hρ F hF omega hd hact htransform p a).right =
      s.integrateRepresentation ρ hρ a := rfl

/-- The actual developing map intertwines the source action and the constructed
actual affine action. -/
theorem developmentAffineRepresentation_smul (a : Γ) (x : N) :
    s.developmentAffineRepresentation ρ hρ F hF omega hd hact htransform p a • F x =
      F (a • x) :=
  (s.development_affine_equivariance ρ hρ F hF omega hd hact htransform p a x).symm

/-- Injectivity of the actual development and faithfulness of the source action
imply faithfulness of the constructed affine representation. -/
theorem developmentAffineRepresentation_injective [FaithfulSMul Γ N]
    (hinj : Function.Injective F) :
    Function.Injective
      (s.developmentAffineRepresentation ρ hρ F hF omega hd hact htransform p) :=
  affineRepresentationOfDevelopment_injective (s.integrateRepresentation ρ hρ) F p
    (s.development_affine_equivariance ρ hρ F hF omega hd hact htransform p) hinj

end LieAlgebra.OrderedIntegration
