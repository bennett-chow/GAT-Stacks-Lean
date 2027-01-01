/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.OrderedAction
import RicciFlow.Geometry.LieGroup.VectorExponential
import RicciFlow.Algebra.Lie.DerivationAction

/-! # Integrating an arbitrary Lie derivation to a smooth group action

Given an actual tangent Lie equivalence and global ordered exponential
coordinates, the convergent derivation representation is transported through
that equivalence and integrated. This constructs the actual group action,
proves its joint smoothness, and identifies its infinitesimal action. The
ideal algebra need not be abelian, and the derivation need not be nilpotent.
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
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [cL : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := cL.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)

private def transportedExpRepresentation (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (D : LieDerivation ℝ L L) : Representation ℝ (Multiplicative ℝ) (GroupLieAlgebra I G) :=
  e.toLinearEquiv.conjRingEquiv.toMonoidHom.comp D.normedExpRepresentation

omit [FiniteDimensional ℝ E] [T2Space G] [I.Boundaryless] in
private theorem transportedExpRepresentation_apply (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (D : LieDerivation ℝ L L) (t : Multiplicative ℝ) (v : GroupLieAlgebra I G) :
    transportedExpRepresentation e D t v = e (D.normedExpRepresentation t (e.symm v)) := rfl

omit [FiniteDimensional ℝ E] [T2Space G] [I.Boundaryless] in
private theorem transportedExpRepresentation_map_lie (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (D : LieDerivation ℝ L L) (t : Multiplicative ℝ) (v w : GroupLieAlgebra I G) :
    transportedExpRepresentation e D t ⁅v, w⁆ =
      ⁅transportedExpRepresentation e D t v, transportedExpRepresentation e D t w⁆ := by
  simp only [transportedExpRepresentation_apply, e.symm.map_lie,
    D.normedExpRepresentation_map_lie, e.map_lie]

/-- The actual smooth automorphism action integrating a prescribed Lie derivation. -/
def derivationAction (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G) (D : LieDerivation ℝ L L) :
    Multiplicative ℝ →* MulAut G :=
  c.integrateRepresentation (transportedExpRepresentation e D)
    (transportedExpRepresentation_map_lie e D)

/-- The actual identity differential of the integrated action is the transported
convergent derivation exponential. -/
theorem homTangentMap_derivationAction
    (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G) (D : LieDerivation ℝ L L)
    (t : Multiplicative ℝ) (v : GroupLieAlgebra I G) :
    homTangentMap (I := I) (I' := I) (c.derivationAction e D t).toMonoidHom v =
      e (D.normedExpRepresentation t (e.symm v)) :=
  c.homTangentMap_integrateRepresentation (transportedExpRepresentation e D)
    (transportedExpRepresentation_map_lie e D) t v

set_option backward.isDefEq.respectTransparency false in
/-- The constructed group action is jointly smooth in real time and group point. -/
theorem contMDiff_derivationAction
    (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G) (D : LieDerivation ℝ L L) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : Multiplicative ℝ × G => c.derivationAction e D p.1 p.2) := by
  apply c.contMDiff_integrateRepresentation
  intro v
  let f : L →L[ℝ] E := (show L →ₗ[ℝ] E from e.toLinearMap).toContinuousLinearMap
  have h := f.contDiff.comp (D.contDiff_normedExpRepresentation_apply (e.symm v))
  exact h.contMDiff

set_option backward.isDefEq.respectTransparency false in
/-- Differentiating the actual action along the actual real one-parameter curve
gives the prescribed derivation, transported to the canonical tangent algebra. -/
theorem hasDerivAt_homTangentMap_derivationAction
    (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G) (D : LieDerivation ℝ L L)
    (u : ℝ) (v : GroupLieAlgebra I G) :
    HasDerivAt (F := E) (fun t => homTangentMap (I := I) (I' := I)
      (c.derivationAction e D (oneParameterCurve (I := 𝓘(ℝ, ℝ))
        (G := Multiplicative ℝ) u t)).toMonoidHom v)
      (u • (show E from e (D (e.symm v)))) 0 := by
  simp only [homTangentMap_derivationAction, Multiplicative.oneParameterCurve_eq,
    smul_eq_mul]
  let f : L →L[ℝ] E := (show L →ₗ[ℝ] E from e.toLinearMap).toContinuousLinearMap
  have hd : HasDerivAt (fun s : ℝ => D.normedExpRepresentation (Multiplicative.ofAdd s)
      (e.symm v)) (D (e.symm v)) 0 := by
    simpa only [show Multiplicative.ofAdd (0 : ℝ) = 1 from rfl, map_one,
      Module.End.one_apply] using! D.hasDerivAt_normedExpRepresentation_apply (e.symm v) 0
  have he := f.hasFDerivAt.comp_hasDerivAt 0 hd
  have hs : HasDerivAt (fun t : ℝ => t * u) u 0 := by
    simpa only [id_eq, one_mul] using! (hasDerivAt_id (0 : ℝ)).mul_const u
  simpa only [Function.comp_def] using! he.scomp_of_eq 0 hs (by simp)

end LieGroup.OrderedExponentialCoordinates
