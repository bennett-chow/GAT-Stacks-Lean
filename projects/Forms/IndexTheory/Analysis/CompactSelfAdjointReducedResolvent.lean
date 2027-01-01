import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic

/-! # Reduced resolvents of compact self-adjoint operators

At a nonzero real parameter, the shifted operator is invertible on the
orthogonal complement of its eigenspace. Its reduced resolvent extends that
inverse by zero on the eigenspace.
-/
noncomputable section
open Module.End
open scoped InnerProductSpace

namespace IndexTheory.Analysis
variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
variable (T : V →L[𝕜] V) (hc : IsCompactOperator T) (hs : IsSelfAdjoint T)
  (μ : ℝ) (hμ : μ ≠ 0)

private def complementRestriction :
    (eigenspace T.toLinearMap (μ : 𝕜))ᗮ →L[𝕜]
      (eigenspace T.toLinearMap (μ : 𝕜))ᗮ :=
  T.restrict (hs.isSymmetric.invariant_orthogonalComplement_eigenspace (μ : 𝕜))

private theorem complementRestriction_no_eigenvalue :
    ¬ HasEigenvalue (complementRestriction T hs μ).toLinearMap (μ : 𝕜) := by
  rw [hasEigenvalue_iff]
  apply not_not.mpr
  exact eigenspace_restrict_eq_bot
    (hs.isSymmetric.invariant_orthogonalComplement_eigenspace (μ : 𝕜))
    (Submodule.isOrtho_orthogonal_right _).disjoint

include hc hμ in
private theorem complementShift_bijective :
    Function.Bijective ((μ : 𝕜) • (1 : (eigenspace T.toLinearMap (μ : 𝕜))ᗮ →L[𝕜]
      (eigenspace T.toLinearMap (μ : 𝕜))ᗮ) - complementRestriction T hs μ) := by
  have hc' : IsCompactOperator (complementRestriction T hs μ) :=
    hc.restrict' (hs.isSymmetric.invariant_orthogonalComplement_eigenspace (μ : 𝕜))
  have hm : (μ : 𝕜) ≠ 0 := by exact_mod_cast hμ
  have hr := (hc'.hasEigenvalue_or_mem_resolventSet hm).resolve_left
    (complementRestriction_no_eigenvalue T hs μ)
  rw [spectrum.mem_resolventSet_iff] at hr
  exact ContinuousLinearMap.isUnit_iff_bijective.mp hr

private def complementShiftEquiv :
    (eigenspace T.toLinearMap (μ : 𝕜))ᗮ ≃L[𝕜]
      (eigenspace T.toLinearMap (μ : 𝕜))ᗮ :=
  ContinuousLinearEquiv.ofBijective
    ((μ : 𝕜) • 1 - complementRestriction T hs μ)
    (LinearMap.ker_eq_bot.mpr (complementShift_bijective T hc hs μ hμ).1)
    (LinearMap.range_eq_top.mpr (complementShift_bijective T hc hs μ hμ).2)

/-- The inverse of `μ I - T` on the complement of its eigenspace, extended by zero. -/
def compactSelfAdjointReducedResolvent : V →L[𝕜] V :=
  (eigenspace T.toLinearMap (μ : 𝕜))ᗮ.subtypeL ∘L
    (complementShiftEquiv T hc hs μ hμ).symm.toContinuousLinearMap ∘L
    (eigenspace T.toLinearMap (μ : 𝕜))ᗮ.orthogonalProjectionOnto

/-- The reduced resolvent is self-adjoint. -/
theorem compactSelfAdjointReducedResolvent_isSelfAdjoint :
    IsSelfAdjoint (compactSelfAdjointReducedResolvent T hc hs μ hμ) := by
  let K := (eigenspace T.toLinearMap (μ : 𝕜))ᗮ
  let e := complementShiftEquiv T hc hs μ hμ
  have he : e.toLinearEquiv.IsSymmetric :=
    (LinearMap.IsSymmetric.smul (by simp) LinearMap.IsSymmetric.one).sub
      (hs.isSymmetric.restrict_invariant
        (hs.isSymmetric.invariant_orthogonalComplement_eigenspace (μ : 𝕜)))
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro x y
  change inner 𝕜 (e.symm (K.orthogonalProjectionOnto x) : V) y =
    inner 𝕜 x (e.symm (K.orthogonalProjectionOnto y) : V)
  rw [← K.inner_orthogonalProjectionOnto_eq_of_mem_left,
    ← K.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact he.toLinearMap_symm _ _

/-- The shifted operator times its reduced resolvent is the complementary projection. -/
theorem compactSelfAdjointReducedResolvent_left :
    ((μ : 𝕜) • 1 - T) ∘L compactSelfAdjointReducedResolvent T hc hs μ hμ =
      1 - (eigenspace T.toLinearMap (μ : 𝕜)).starProjection := by
  rw [← Submodule.starProjection_orthogonal']
  ext x
  exact congrArg Subtype.val
    ((complementShiftEquiv T hc hs μ hμ).apply_symm_apply
      ((eigenspace T.toLinearMap (μ : 𝕜))ᗮ.orthogonalProjectionOnto x))

/-- The reduced resolvent times the shifted operator is the complementary projection. -/
theorem compactSelfAdjointReducedResolvent_right :
    compactSelfAdjointReducedResolvent T hc hs μ hμ ∘L ((μ : 𝕜) • 1 - T) =
      1 - (eigenspace T.toLinearMap (μ : 𝕜)).starProjection := by
  have hA : IsSelfAdjoint ((μ : 𝕜) • (1 : V →L[𝕜] V) - T) := by
    exact ((LinearMap.IsSymmetric.smul (by simp) LinearMap.IsSymmetric.one).sub
      hs.isSymmetric).isSelfAdjoint
  have hG := compactSelfAdjointReducedResolvent_isSelfAdjoint T hc hs μ hμ
  have hP := (eigenspace T.toLinearMap (μ : 𝕜)).starProjection_isSymmetric.isSelfAdjoint
  have h := congrArg star (compactSelfAdjointReducedResolvent_left T hc hs μ hμ)
  simpa only [← ContinuousLinearMap.mul_def, star_mul, hA.star_eq, hG.star_eq,
    star_sub, star_one, hP.star_eq] using h

/-- The reduced resolvent takes values orthogonal to the eigenspace. -/
theorem compactSelfAdjointReducedResolvent_projection_left :
    (eigenspace T.toLinearMap (μ : 𝕜)).starProjection ∘L
      compactSelfAdjointReducedResolvent T hc hs μ hμ = 0 := by
  ext x
  change (eigenspace T.toLinearMap (μ : 𝕜)).starProjection
      ((complementShiftEquiv T hc hs μ hμ).symm
        ((eigenspace T.toLinearMap (μ : 𝕜))ᗮ.orthogonalProjectionOnto x) : V) = 0
  rw [Submodule.starProjection_apply,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal]
  · rfl
  · exact Subtype.prop _

/-- The reduced resolvent vanishes on the eigenspace. -/
theorem compactSelfAdjointReducedResolvent_projection_right :
    compactSelfAdjointReducedResolvent T hc hs μ hμ ∘L
      (eigenspace T.toLinearMap (μ : 𝕜)).starProjection = 0 := by
  have hG := compactSelfAdjointReducedResolvent_isSelfAdjoint T hc hs μ hμ
  have hP := (eigenspace T.toLinearMap (μ : 𝕜)).starProjection_isSymmetric.isSelfAdjoint
  have h := congrArg star
    (compactSelfAdjointReducedResolvent_projection_left T hc hs μ hμ)
  simpa only [← ContinuousLinearMap.mul_def, star_mul, hG.star_eq, hP.star_eq,
    star_zero] using h

end IndexTheory.Analysis
