/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.IntegratedAffineDevelopment
import RicciFlow.Geometry.LieGroup.IntegrationActionImage
import RicciFlow.Geometry.LieGroup.AffineImageQuotient
import RicciFlow.Algebra.Group.AffineImage

/-! # Affine quotient descent for the original Lie-algebra coframe

The actual developing diffeomorphism descends to the actual affine image.
The translation index is exactly the size of the original linear holonomy
image, without assuming a split extension or faithful linear holonomy.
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
private local instance (s : OrderedIntegration L) : LocallyCompactSpace s.Group :=
  s.coordinates.diffeomorph.toHomeomorph.locallyCompactSpace_iff.mp inferInstance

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

/-- The actual affine image has translation index exactly equal to the size
of the original linear holonomy image. This also covers infinite images,
using the standard `Nat.card` and subgroup-index conventions. -/
theorem developmentAffineRepresentation_translation_index :
    (translationKernel
      (s.developmentAffineRepresentation ρ hρ F hF omega hd hact htransform p).range).index =
      Nat.card (Set.range ρ) := by
  rw [translationKernel_range_index]
  change Nat.card (s.integrateRepresentation ρ hρ).range = Nat.card (Set.range ρ)
  exact s.card_range_integrateRepresentation ρ hρ

/-- Finite original holonomy produces the actual finite translation index. -/
theorem developmentAffineRepresentation_translation_finiteIndex [Finite (Set.range ρ)] :
    (translationKernel
      (s.developmentAffineRepresentation ρ hρ F hF omega hd hact htransform p).range).FiniteIndex :=
    by
  constructor
  rw [s.developmentAffineRepresentation_translation_index]
  exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩

section Quotient
variable [T2Space N] [LocallyCompactSpace N]
  [ProperlyDiscontinuousSMul Γ N] [IsCancelSMul Γ N]
  [ContinuousConstSMul Γ N] [ContMDiffConstSMul J 1 Γ N]
  (e : N ≃ₘ^1⟮J, s.model⟯ s.Group)
  (he : ∀ x, s.tangentEquiv.toLinearEquiv.toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
    (leftTrivializedDifferential (I := s.model) (J := J) e x) = omega x)

/-- The same original coframe and actual developing map give a C¹
identification of the original quotient with the quotient by its actual affine
image. Proper discontinuity and freeness of that image are derived. -/
def integratedAffineQuotientDiffeomorph :=
  LieGroup.affineImageQuotientDiffeomorph
    (s.developmentAffineRepresentation ρ hρ e (e.contMDiff.mdifferentiable (by simp)) omega he
      (fun a => (contMDiff_const_smul (I := J) (n := 1) a).mdifferentiable (by simp)) htransform p)
    e (fun a x => (s.developmentAffineRepresentation_smul ρ hρ e
      (e.contMDiff.mdifferentiable (by simp)) omega he
      (fun a => (contMDiff_const_smul (I := J) (n := 1) a).mdifferentiable (by simp))
      htransform p a x).symm)
    (fun a => s.contMDiff_integrateRepresentation ρ hρ a)

/-- Quotient descent preserves the exact representative developing map. -/
theorem integratedAffineQuotientDiffeomorph_mk (x : N) :
    s.integratedAffineQuotientDiffeomorph ρ hρ omega htransform p e he
      (Quotient.mk (MulAction.orbitRel Γ N) x) =
      Quotient.mk _ (e x) := rfl

end Quotient
end LieAlgebra.OrderedIntegration
