/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.SolvableIntegration

/-! # Integrating automorphism representations of an abstract Lie algebra

An actual ordered integration transports a bracket-preserving representation
of its abstract Lie algebra to a smooth action by group automorphisms. Its
identity differential is exactly the transported original action.
-/

noncomputable section
open scoped Manifold ContDiff
open LieGroup
namespace LieAlgebra.OrderedIntegration
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
  {Γ : Type*} [_root_.Group Γ]
private local instance (s : OrderedIntegration L) :
    LieGroup s.model (minSmoothness ℝ 3) s.Group :=
  LieGroup.of_le (n := ∞) (by simp)

private def transportedRepresentation (s : OrderedIntegration L) (ρ : Representation ℝ Γ L) :
    Representation ℝ Γ (GroupLieAlgebra s.model s.Group) :=
  s.tangentEquiv.toLinearEquiv.conjRingEquiv.toMonoidHom.comp ρ

private theorem transportedRepresentation_map_lie (s : OrderedIntegration L)
    (ρ : Representation ℝ Γ L) (hρ : ∀ a v w, ρ a ⁅v, w⁆ = ⁅ρ a v, ρ a w⁆)
    (a : Γ) (v w : GroupLieAlgebra s.model s.Group) :
    transportedRepresentation s ρ a ⁅v, w⁆ =
      ⁅transportedRepresentation s ρ a v, transportedRepresentation s ρ a w⁆ := by
  change s.tangentEquiv (ρ a (s.tangentEquiv.symm ⁅v, w⁆)) =
    ⁅s.tangentEquiv (ρ a (s.tangentEquiv.symm v)),
      s.tangentEquiv (ρ a (s.tangentEquiv.symm w))⁆
  rw [s.tangentEquiv.symm.map_lie, hρ, s.tangentEquiv.map_lie]

/-- A bracket-preserving representation on the original algebra produces an
actual automorphism action on its constructed integrating group. -/
def integrateRepresentation (s : OrderedIntegration L) (ρ : Representation ℝ Γ L)
    (hρ : ∀ a v w, ρ a ⁅v, w⁆ = ⁅ρ a v, ρ a w⁆) : Γ →* MulAut s.Group :=
  s.coordinates.integrateRepresentation (transportedRepresentation s ρ)
    (transportedRepresentation_map_lie s ρ hρ)

/-- Every constructed automorphism is smooth on the actual integrating manifold. -/
theorem contMDiff_integrateRepresentation (s : OrderedIntegration L)
    (ρ : Representation ℝ Γ L) (hρ : ∀ a v w, ρ a ⁅v, w⁆ = ⁅ρ a v, ρ a w⁆) (a : Γ) :
    ContMDiff s.model s.model ∞ (s.integrateRepresentation ρ hρ a) := by
  let F : GroupLieAlgebra s.model s.Group →ₗ⁅ℝ⁆ GroupLieAlgebra s.model s.Group :=
    { transportedRepresentation s ρ a with
      map_lie' := transportedRepresentation_map_lie s ρ hρ a _ _ }
  exact s.coordinates.contMDiff_integrateHom F

set_option backward.isDefEq.respectTransparency false in
/-- The actual identity differential of the action agrees with the original
representation under the specified canonical tangent equivalence. -/
theorem homTangentMap_integrateRepresentation (s : OrderedIntegration L)
    (ρ : Representation ℝ Γ L) (hρ : ∀ a v w, ρ a ⁅v, w⁆ = ⁅ρ a v, ρ a w⁆)
    (a : Γ) (v : L) :
    homTangentMap (I := s.model) (I' := s.model)
      (s.integrateRepresentation ρ hρ a).toMonoidHom (s.tangentEquiv v) =
        s.tangentEquiv (ρ a v) := by
  have h := s.coordinates.homTangentMap_integrateRepresentation
    (transportedRepresentation s ρ) (transportedRepresentation_map_lie s ρ hρ)
    a (s.tangentEquiv v)
  change _ = s.tangentEquiv (ρ a (s.tangentEquiv.symm (s.tangentEquiv v))) at h
  simpa only [s.tangentEquiv.symm_apply_apply] using! h

set_option backward.isDefEq.respectTransparency false in
/-- Faithfulness of the original representation is retained by the actual
integrated action, as detected by its identity differential. -/
theorem integrateRepresentation_injective (s : OrderedIntegration L)
    (ρ : Representation ℝ Γ L) (hρ : ∀ a v w, ρ a ⁅v, w⁆ = ⁅ρ a v, ρ a w⁆)
    (hinj : Function.Injective ρ) : Function.Injective (s.integrateRepresentation ρ hρ) := by
  intro a b hab
  apply hinj
  ext v
  apply s.tangentEquiv.injective
  have h := congrArg (fun f : MulAut s.Group =>
    homTangentMap (I := s.model) (I' := s.model) f.toMonoidHom (s.tangentEquiv v)) hab
  simpa only [s.homTangentMap_integrateRepresentation] using! h

end LieAlgebra.OrderedIntegration
