/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.InnerProductSpace.ProjectionPerturbation
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Projection isomorphisms between nearby complete subspaces

If the operator gap of two orthogonal projections is less than one, projection
from one subspace to the other is a genuine continuous linear equivalence.
Surjectivity follows from the quadratic compression estimate and a Neumann inverse;
it is not assumed from equality of dimensions or a pictorial graph argument.
-/
open ContinuousLinearMap
noncomputable section
namespace Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P Q : Submodule ℝ E) [CompleteSpace P] [CompleteSpace Q]

/-- Orthogonal projection between nearby complete subspaces is invertible.
The forward norm is at most one and the inverse norm is controlled by the gap. -/
theorem exists_projection_continuousLinearEquiv
    (hgap : ‖P.starProjection - Q.starProjection‖ < 1) :
    ∃ e : P ≃L[ℝ] Q, (∀ x : P, e x = Q.orthogonalProjectionOnto (x : E)) ∧
      ‖(e : P →L[ℝ] Q)‖ ≤ 1 ∧
      ‖(e.symm : Q →L[ℝ] P)‖ ≤ (1 - ‖P.starProjection - Q.starProjection‖)⁻¹ := by
  let f : P →L[ℝ] Q := Q.orthogonalProjectionOnto.comp P.subtypeL
  let g : Q →L[ℝ] P := P.orthogonalProjectionOnto.comp Q.subtypeL
  have hlower (x : P) : (1 - ‖P.starProjection - Q.starProjection‖) * ‖x‖ ≤ ‖f x‖ := by
    have hp : P.starProjection (x : E) = x := P.starProjection_eq_self_iff.mpr x.property
    have hb := le_opNorm (P.starProjection - Q.starProjection) (x : E)
    simp only [sub_apply, hp] at hb
    have ht := norm_sub_norm_le (x : E) (Q.starProjection (x : E))
    change (1 - ‖P.starProjection - Q.starProjection‖) * ‖(x : E)‖ ≤
      ‖Q.starProjection (x : E)‖
    nlinarith
  have hinj : Function.Injective f := by
    intro x y hxy
    have hz : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h := hlower (x - y)
    rw [hz, norm_zero] at h
    have hn : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  have hcomp : ‖f.comp g - 1‖ ≤ ‖P.starProjection - Q.starProjection‖ ^ 2 := by
    apply opNorm_le_bound _ (sq_nonneg _)
    intro x
    change ‖Q.starProjection (P.starProjection (x : E)) - (x : E)‖ ≤ _
    simpa only [norm_sub_rev, Submodule.norm_coe] using
      Q.norm_starProjection_starProjection_sub_le_sq P x.property
  have hsmall : ‖1 - f.comp g‖ < 1 := by
    rw [norm_sub_rev (1 : Q →L[ℝ] Q) (f.comp g)]
    apply hcomp.trans_lt
    exact pow_lt_one₀ (norm_nonneg _) hgap (by norm_num)
  have hi : IsUnit (f.comp g) := by
    simpa only [sub_sub_cancel] using IsUnit.one_sub_of_norm_lt_one (R := Q →L[ℝ] Q) hsmall
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hi).2 y
    exact ⟨g x, hx⟩
  let e : P ≃L[ℝ] Q := ContinuousLinearEquiv.ofBijective f
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  have he (x : P) : e x = f x := rfl
  refine ⟨e, (fun x => he x), ?_, ?_⟩
  · apply opNorm_le_bound _ (by norm_num)
    intro x
    change ‖e x‖ ≤ 1 * ‖x‖
    rw [he, one_mul]
    exact Q.norm_orthogonalProjectionOnto_apply_le x
  · have hpos : 0 < 1 - ‖P.starProjection - Q.starProjection‖ := sub_pos.mpr hgap
    apply opNorm_le_bound _ (inv_nonneg.mpr hpos.le)
    intro y
    have h := hlower (e.symm y)
    rw [← he, e.apply_symm_apply] at h
    exact (le_inv_mul_iff₀ hpos).mpr h

end Submodule
