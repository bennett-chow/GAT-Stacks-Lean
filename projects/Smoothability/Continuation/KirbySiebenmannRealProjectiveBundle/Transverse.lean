import Continuation.KirbySiebenmannRealProjectiveBundle.Affine
import Mathlib.LinearAlgebra.Quotient.Basic

/-! In affine coordinates the real projective quotient section is the negative identity. -/
noncomputable section
open Set
open scoped LinearAlgebra.Projectivization
namespace Projectivization
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : F →L[ℝ] ℝ)

private def translateHyperplane (u : F) (hu : f u = 1) : {w : F // f w = 1} ≃ₜ f.ker :=
  (Homeomorph.subRight u).subtype fun w => by
    change f w = 1 ↔ f (w - u) = 0
    rw [map_sub, hu, sub_eq_zero]

/-- Center the actual projective chart at a given vector with f(u)=1. -/
def affineCenteredHomeomorph (u : F) (hu : f u = 1) : affineDomain f ≃ₜ f.ker :=
  (affineHomeomorph f).trans (translateHyperplane f u hu)

private def subtractAlong (l : affineDomain f) : F →ₗ[ℝ] f.ker := by
  let r := affineRepresentative f l.val
  let g := (LinearMap.id : F →ₗ[ℝ] F) - f.toLinearMap.smulRight r
  apply g.codRestrict f.ker
  intro w
  change f (w - f w • r) = 0
  have h := (affineHomeomorph f l).property
  change f r = 1 at h
  rw [map_sub, map_smul, smul_eq_mul, h, mul_one, sub_self]

private theorem submodule_eq_span_affineRepresentative (l : affineDomain f) :
    l.val.submodule = ℝ ∙ affineRepresentative f l.val := by
  let w := affineHomeomorph f l
  have h := congrArg Subtype.val ((affineHomeomorph f).symm_apply_apply l)
  change mk ℝ w.val _ = l.val at h
  exact (congrArg Projectivization.submodule h).symm

/-- Express the original quotient by the actual projective line in the fixed model ker f.
The inverse returns the class of the same vector in the original quotient. -/
def quotientChartLinearEquiv (l : affineDomain f) : (F ⧸ l.val.submodule) ≃ₗ[ℝ] f.ker := by
  let g := subtractAlong f l
  have hg : l.val.submodule ≤ g.ker := by
    rw [submodule_eq_span_affineRepresentative f l, Submodule.span_singleton_le_iff_mem]
    apply Subtype.ext
    change affineRepresentative f l.val - f (affineRepresentative f l.val) • _ = 0
    have h := (affineHomeomorph f l).property
    change f (affineRepresentative f l.val) = 1 at h
    rw [h, one_smul, sub_self]
  let L := l.val.submodule.liftQ g hg
  refine LinearEquiv.ofLinearMap L (l.val.submodule.mkQ.comp f.ker.subtype) ?_ ?_
  · ext w
    change w.val - f w.val • affineRepresentative f l.val = w.val
    rw [show f w.val = 0 from w.property, zero_smul, sub_zero]
  · apply l.val.submodule.linearMap_qext
    ext w
    change l.val.submodule.mkQ (w - f w • affineRepresentative f l.val) =
      l.val.submodule.mkQ w
    rw [map_sub, map_smul]
    have hr : affineRepresentative f l.val ∈ l.val.submodule :=
      submodule_eq_span_affineRepresentative f l ▸ Submodule.mem_span_singleton_self _
    rw [show l.val.submodule.mkQ (affineRepresentative f l.val) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr hr, smul_zero, sub_zero]

/-- A fixed nonzero vector gives zero in precisely one of the original line quotients. -/
theorem quotient_section_zero_iff (u : F) (hu : u ≠ 0) (l : ℙ ℝ F) :
    l.submodule.mkQ u = 0 ↔ l = mk ℝ u hu := by
  induction l using Projectivization.ind with
  | h v hv =>
    change (Submodule.Quotient.mk u : F ⧸ (ℝ ∙ v)) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    exact ((mk_eq_mk_iff' ℝ u v hu hv).symm).trans eq_comm

/-- The section p ↦ [u] of the tautological quotient has precisely the negative-identity
formula in the genuine projective chart centered at u, in its actual quotient trivialization. -/
theorem quotient_section_centered (u : F) (hu : f u = 1) (l : affineDomain f) :
    quotientChartLinearEquiv f l (l.val.submodule.mkQ u) = -affineCenteredHomeomorph f u hu l := by
  apply Subtype.ext
  change u - f u • affineRepresentative f l.val = -(affineRepresentative f l.val - u)
  rw [hu, one_smul, neg_sub]

end Projectivization
