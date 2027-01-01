/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.OrderedCoordinatesSmooth
import RicciFlow.Geometry.LieGroup.HomUnique

/-! # Integrating bracket-preserving representations

Global ordered exponential coordinates integrate a representation preserving
the canonical tangent bracket to an actual action by group automorphisms.
The action law follows from equality of actual identity differentials.
Smooth variation of the original representation gives joint smoothness of
this actual group action.
-/

noncomputable section
open Function Manifold
open scoped Manifold ContDiff
namespace LieGroup.OrderedExponentialCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]
  {ι : Type*} [Fintype ι]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- Integration preserves the identity tangent map. -/
theorem integrateHom_id (c : OrderedExponentialCoordinates (I := I) (G := G) ι) :
    c.integrateHom (LieHom.id : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I G) =
      MonoidHom.id G := by
  let _ : ContractibleSpace G := c.contractibleSpace
  apply hom_eq_of_homTangentMap_eq _ _ (c.contMDiff_integrateHom _) contMDiff_id
  ext v
  rw [c.homTangentMap_integrateHom, homTangentMap_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Integration preserves composition of tangent Lie endomorphisms. -/
theorem integrateHom_comp (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (F H : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I G) :
    c.integrateHom (F.comp H) = (c.integrateHom F).comp (c.integrateHom H) := by
  let _ : ContractibleSpace G := c.contractibleSpace
  apply hom_eq_of_homTangentMap_eq (c.integrateHom (F.comp H))
    ((c.integrateHom F).comp (c.integrateHom H)) (c.contMDiff_integrateHom _)
    ((c.contMDiff_integrateHom F).comp (c.contMDiff_integrateHom H))
  rw [homTangentMap_comp _ _ (c.contMDiff_integrateHom H) (c.contMDiff_integrateHom F)]
  ext v
  simp only [homTangentMap_integrateHom, ContinuousLinearMap.comp_apply]
  rfl

variable {Γ : Type*} [Group Γ]

private def representationLieHom (ρ : Representation ℝ Γ (GroupLieAlgebra I G))
    (hρ : ∀ a v w, ρ a ⁅v, w⁆ = ⁅ρ a v, ρ a w⁆) (a : Γ) :
    GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I G where
  __ := ρ a
  map_lie' := hρ a _ _

private def integratedFunctionAction
    (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (ρ : Representation ℝ Γ (GroupLieAlgebra I G))
    (hρ : ∀ a v w, ρ a ⁅v, w⁆ = ⁅ρ a v, ρ a w⁆) : Γ →* Function.End G where
  toFun a g := c.integrateHom (representationLieHom ρ hρ a) g
  map_one' := by
    have he : representationLieHom ρ hρ 1 = LieHom.id := by
      ext v
      exact congrArg (fun T => T v) ρ.map_one
    change (fun g => c.integrateHom (representationLieHom ρ hρ 1) g) = id
    rw [he, c.integrateHom_id]
    rfl
  map_mul' a b := by
    have he : representationLieHom ρ hρ (a * b) =
        (representationLieHom ρ hρ a).comp (representationLieHom ρ hρ b) := by
      ext v
      exact congrArg (fun T => T v) (ρ.map_mul a b)
    change (fun g => c.integrateHom (representationLieHom ρ hρ (a * b)) g) =
      (fun g => c.integrateHom (representationLieHom ρ hρ a)
        (c.integrateHom (representationLieHom ρ hρ b) g))
    rw [he, c.integrateHom_comp]
    rfl

/-- A bracket-preserving linear representation integrates to an actual group
action by automorphisms. No group action or integrating map is assumed. -/
def integrateRepresentation (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (ρ : Representation ℝ Γ (GroupLieAlgebra I G))
    (hρ : ∀ a v w, ρ a ⁅v, w⁆ = ⁅ρ a v, ρ a w⁆) : Γ →* MulAut G where
  toFun a :=
    { (integratedFunctionAction c ρ hρ).toHomPerm a with
      map_mul' := (c.integrateHom (representationLieHom ρ hρ a)).map_mul }
  map_one' := by
    apply MulEquiv.ext
    intro g
    exact congrFun (integratedFunctionAction c ρ hρ).map_one g
  map_mul' a b := by
    apply MulEquiv.ext
    intro g
    exact congrFun ((integratedFunctionAction c ρ hρ).map_mul a b) g

/-- Each automorphism's actual identity differential is the original representation. -/
theorem homTangentMap_integrateRepresentation
    (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (ρ : Representation ℝ Γ (GroupLieAlgebra I G))
    (hρ : ∀ a v w, ρ a ⁅v, w⁆ = ⁅ρ a v, ρ a w⁆)
    (a : Γ) (v : GroupLieAlgebra I G) :
    homTangentMap (I := I) (I' := I) (c.integrateRepresentation ρ hρ a).toMonoidHom v =
      ρ a v := c.homTangentMap_integrateHom (representationLieHom ρ hρ a) v

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K}
  [TopologicalSpace Γ] [ChartedSpace K Γ]

/-- Smoothness of the tangent representation yields joint smoothness of the
constructed actual automorphism action. -/
theorem contMDiff_integrateRepresentation
    (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (ρ : Representation ℝ Γ (GroupLieAlgebra I G))
    (hρ : ∀ a v w, ρ a ⁅v, w⁆ = ⁅ρ a v, ρ a w⁆)
    (hs : ∀ v : GroupLieAlgebra I G, ContMDiff J 𝓘(ℝ, E) ∞ (fun a => (show E from ρ a v))) :
    ContMDiff (J.prod I) I ∞ (fun p : Γ × G => c.integrateRepresentation ρ hρ p.1 p.2) :=
  c.contMDiff_integrateHom_family (representationLieHom ρ hρ) hs

end LieGroup.OrderedExponentialCoordinates
