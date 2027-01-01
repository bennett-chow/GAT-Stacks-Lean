/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.OneParameter
import RicciFlow.Geometry.LieGroup.HomMetric

/-! # Naturality of Lie-group one-parameter subgroups and exponential

Smooth homomorphisms carry the constructed integral curves to those of their
actual identity differentials. This follows from the chain rule and uniqueness.
-/

noncomputable section
open Function Manifold
open scoped Manifold ContDiff

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']

set_option backward.isDefEq.respectTransparency false in
/-- A smooth homomorphism carries an invariant integral curve to the invariant
integral curve of its actual identity differential. -/
theorem isMIntegralCurve_hom {v : GroupLieAlgebra I G} {γ : ℝ → G}
    (hγ : IsMIntegralCurve γ (mulInvariantVectorField v))
    (f : G →* G') (hf : ContMDiff I I' ∞ f) :
    IsMIntegralCurve (f ∘ γ)
      (mulInvariantVectorField (homTangentMap (I := I) (I' := I') f v)) := by
  intro t
  apply ((hf.mdifferentiableAt (x := γ t) (by simp)).hasMFDerivAt.comp t
    (hγ t)).congr_mfderiv
  ext
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
  exact mfderiv_hom_mulInvariantVectorField f hf (γ t) v

variable [CompleteSpace E] [T2Space G] [BoundarylessManifold I G]
  [CompleteSpace E'] [T2Space G'] [BoundarylessManifold I' G']

/-- Naturality of the actual global one-parameter curves under a smooth homomorphism. -/
theorem map_oneParameterCurve (f : G →* G') (hf : ContMDiff I I' ∞ f)
    (v : GroupLieAlgebra I G) (t : ℝ) :
    f (oneParameterCurve v t) =
      oneParameterCurve (homTangentMap (I := I) (I' := I') f v) t := by
  exact congrFun (eq_oneParameterCurve
    (isMIntegralCurve_hom (isMIntegralCurve_oneParameterCurve v) f hf) (by simp)) t

/-- The Lie-group exponential commutes with every smooth homomorphism. -/
theorem map_exp (f : G →* G') (hf : ContMDiff I I' ∞ f) (v : GroupLieAlgebra I G) :
    f (exp v) = exp (homTangentMap (I := I) (I' := I') f v) :=
  map_oneParameterCurve f hf v 1

end LieGroup
