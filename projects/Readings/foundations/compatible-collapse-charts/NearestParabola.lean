/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Normal coordinates and the focal height of a parabola

The complex plane is considered as a real Euclidean plane. Distances are
the ordinary metric distances to the full range of a smooth parabola.
-/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace RicciFlow.Geometrization.NearestParabola

/-- The Euclidean parabola with curvature one at the origin. -/
def curve (x : ℝ) : ℂ := ⟨x, x ^ 2 / 2⟩

/-- Horizontal coordinate of the intersection of the normal line above x
with the horizontal observation line at height t. -/
def observerX (t x : ℝ) : ℝ := (1 - t) * x + x ^ 3 / 2

/-- The squared metric distance, in Euclidean coordinates. -/
-- BEGIN READER distance_squared
theorem distance_squared (u t x : ℝ) :
    dist (⟨u, t⟩ : ℂ) (curve x) ^ 2 = (u - x) ^ 2 + (t - x ^ 2 / 2) ^ 2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  dsimp [curve]
  ring
-- END READER distance_squared

private theorem distance_gap (t x y : ℝ) :
    dist (⟨observerX t x, t⟩ : ℂ) (curve y) ^ 2 -
      dist (⟨observerX t x, t⟩ : ℂ) (curve x) ^ 2 =
    (y - x) ^ 2 * (1 - t + (y + x) ^ 2 / 4 + x ^ 2 / 2) := by
  simp only [distance_squared, observerX]
  ring

private theorem strict_gap {t : ℝ} (ht : t ≤ 1) {x y : ℝ} (h : y ≠ x) :
    0 < (y - x) ^ 2 * (1 - t + (y + x) ^ 2 / 4 + x ^ 2 / 2) := by
  apply mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  by_cases hx : x = 0
  · subst x
    have h₂ := sq_pos_of_ne_zero h
    simp only [add_zero]
    linarith
  · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (y + x)]

/-- Every normal foot at or below the focal height is the unique global
minimizer of distance to the entire parabola for this observer. -/
-- BEGIN READER unique_foot_on_normal
theorem unique_foot_on_normal {t : ℝ} (ht : t ≤ 1) (x y : ℝ) :
    IsMinOn (dist (⟨observerX t x, t⟩ : ℂ)) (range curve) (curve y) ↔ y = x := by
  constructor
  · intro hmin
    by_contra h
    have hle := isMinOn_iff.mp hmin _ ⟨x, rfl⟩
    have hle₂ := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hle
    linarith [distance_gap t x y, strict_gap ht h]
  · intro heq
    subst y
    apply isMinOn_iff.mpr
    rintro _ ⟨y, rfl⟩
    by_cases hy : y = x
    · simp [hy]
    · apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      linarith [distance_gap t x y, strict_gap ht hy]
-- END READER unique_foot_on_normal

private theorem observer_strictMono {t : ℝ} (ht : t ≤ 1) : StrictMono (observerX t) := by
  intro x y h
  have hq : 0 < (y + x) ^ 2 + x ^ 2 + y ^ 2 := by
    by_cases hzero : y = 0
    · subst y
      nlinarith [sq_pos_of_ne_zero h.ne]
    · nlinarith [sq_pos_of_ne_zero hzero, sq_nonneg x, sq_nonneg (y + x)]
  have hp : 0 < 1 - t + ((y + x) ^ 2 + x ^ 2 + y ^ 2) / 4 := by linarith
  dsimp [observerX]
  nlinarith [mul_pos (sub_pos.mpr h) hp]

private theorem observer_surjective {t : ℝ} (ht : t ≤ 1) : Function.Surjective (observerX t) := by
  intro u
  let L := 2 + |u|
  have hL : 2 ≤ L := by dsimp [L]; linarith [abs_nonneg u]
  have hL₂ : 4 ≤ L ^ 2 := by nlinarith [sq_nonneg (L - 2)]
  have hbound : |u| ≤ observerX t L := by
    dsimp [observerX]
    have hc := mul_nonneg (sub_nonneg.mpr hL₂) (by linarith : 0 ≤ L)
    have hlin := mul_nonneg (sub_nonneg.mpr ht) (by linarith : 0 ≤ L)
    have hmag : |u| = L - 2 := by dsimp [L]; ring
    nlinarith
  have hleft : observerX t (-L) = -observerX t L := by unfold observerX; ring
  have hc : Continuous (observerX t) := by unfold observerX; fun_prop
  have hm : u ∈ Icc (observerX t (-L)) (observerX t L) :=
    ⟨by rw [hleft]; linarith [neg_abs_le u], (le_abs_self u).trans hbound⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -L ≤ L) hc.continuousOn hm
  exact ⟨x, hx⟩

/-- The increasing normal-coordinate map covers the whole observation
line even at the limiting height t = 1. -/
def normalCoordinate {t : ℝ} (ht : t ≤ 1) : ℝ ≃o ℝ :=
  (observer_strictMono ht).orderIsoOfSurjective _ (observer_surjective ht)

/-- The inverse normal coordinate is the actual horizontal nearest-foot
coordinate for every observer on the indicated horizontal line. -/
-- BEGIN READER foot_on_horizontal_line
theorem foot_on_horizontal_line {t : ℝ} (ht : t ≤ 1) (u y : ℝ) :
    IsMinOn (dist (⟨u, t⟩ : ℂ)) (range curve) (curve y) ↔
      y = (normalCoordinate ht).symm u := by
  have he : observerX t ((normalCoordinate ht).symm u) = u :=
    (normalCoordinate ht).apply_symm_apply u
  simpa only [he] using unique_foot_on_normal ht ((normalCoordinate ht).symm u) y
-- END READER foot_on_horizontal_line

private theorem observer_deriv (t : ℝ) :
    HasDerivAt (observerX t) (1 - t) 0 := by
  have ha := HasDerivAt.const_mul (1 - t) (hasDerivAt_id (0 : ℝ))
  have hb := HasDerivAt.div_const ((hasDerivAt_id (0 : ℝ)).pow 3) 2
  change HasDerivAt (fun y : ℝ => (1 - t) * y + y ^ 3 / 2) (1 - t) 0
  simpa [Pi.add_def] using HasDerivAt.add ha hb

/-- The actual projection coordinate stretches horizontal lengths at the
axis by the factor 1/(1-t) below the focal height. -/
-- BEGIN READER foot_derivative_below_focal
theorem foot_derivative_below_focal {t : ℝ} (ht : t < 1) :
    HasDerivAt (normalCoordinate ht.le).symm (1 - t)⁻¹ 0 := by
  have hz : (normalCoordinate ht.le).symm 0 = 0 := by
    apply (normalCoordinate ht.le).injective
    rw [OrderIso.apply_symm_apply]
    change 0 = observerX t 0
    simp [observerX]
  apply HasDerivAt.of_local_left_inverse (normalCoordinate ht.le).symm.continuous.continuousAt
    (f := observerX t)
  · simpa only [hz] using observer_deriv t
  · linarith
  · exact Eventually.of_forall (fun u => (normalCoordinate ht.le).apply_symm_apply u)
-- END READER foot_derivative_below_focal

/-- At focal height the nearest point is still unique everywhere on the
observation line, while its horizontal coordinate has no derivative at
the axis. The identity after composition would have derivative zero. -/
-- BEGIN READER focal_foot_not_differentiable
theorem focal_foot_not_differentiable :
    ¬ DifferentiableAt ℝ (normalCoordinate (le_refl (1 : ℝ))).symm 0 := by
  intro h
  let f := normalCoordinate (le_refl (1 : ℝ))
  have ho : observerX 1 0 = 0 := by simp [observerX]
  have hh : HasDerivAt (fun x => f.symm (observerX 1 x)) 0 0 := by
    have hp : HasDerivAt f.symm (deriv f.symm 0) (observerX 1 0) := by
      rw [ho]
      exact h.hasDerivAt
    have hc := HasDerivAt.comp 0 hp (observer_deriv 1)
    rw [sub_self, mul_zero] at hc
    exact hc
  have he : (fun x => f.symm (observerX 1 x)) = id := funext fun x => f.symm_apply_apply x
  rw [he] at hh
  have hbad := hh.unique (hasDerivAt_id (0 : ℝ))
  norm_num at hbad
-- END READER focal_foot_not_differentiable

/-- Above the focal height the two distinct feet are exactly the global
minimizers of the true distance from the axial observer. -/
-- BEGIN READER two_feet_above_focal
theorem two_feet_above_focal {t : ℝ} (ht : 1 < t) (y : ℝ) :
    IsMinOn (dist (⟨0, t⟩ : ℂ)) (range curve) (curve y) ↔
      y = Real.sqrt (2 * (t - 1)) ∨ y = -Real.sqrt (2 * (t - 1)) := by
  let a := Real.sqrt (2 * (t - 1))
  have ha : a ^ 2 = 2 * (t - 1) := Real.sq_sqrt (by linarith)
  have hg (w : ℝ) : dist (⟨0, t⟩ : ℂ) (curve w) ^ 2 -
      dist (⟨0, t⟩ : ℂ) (curve a) ^ 2 = ((w ^ 2 - a ^ 2) / 2) ^ 2 := by
    simp only [distance_squared, zero_sub, even_two.neg_pow]
    linear_combination (w ^ 2 - a ^ 2) / 2 * ha
  constructor
  · intro h
    have hle := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (isMinOn_iff.mp h _ ⟨a, rfl⟩)
    have hzero : (y ^ 2 - a ^ 2) / 2 = 0 := by nlinarith [hg y]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : y ^ 2 = a ^ 2)
  · intro hy
    have he : y ^ 2 = a ^ 2 := sq_eq_sq_iff_eq_or_eq_neg.mpr hy
    apply isMinOn_iff.mpr
    rintro _ ⟨w, rfl⟩
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    have hclosed := hg y
    rw [he] at hclosed
    nlinarith [hg w, sq_nonneg ((w ^ 2 - a ^ 2) / 2)]
-- END READER two_feet_above_focal

/-- Differentiating an actual normal-foot orthogonality identity along
two differentiable curves in a real inner-product space gives the sign
in the Weingarten formula for the projection. -/
-- BEGIN READER differentiate_normal_foot
theorem differentiate_normal_foot {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v p e : ℝ → E} {v' p' e' : E} {s : ℝ}
    (hv : HasDerivAt v v' s) (hp : HasDerivAt p p' s) (he : HasDerivAt e e' s)
    (hperp : ∀ᶠ t in 𝓝 s, inner ℝ (v t - p t) (e t) = 0) :
    inner ℝ p' (e s) = inner ℝ v' (e s) + inner ℝ (v s - p s) e' := by
  have hd := HasDerivAt.inner ℝ (HasDerivAt.sub hv hp) he
  have hequal : (fun t => inner ℝ ((v - p) t) (e t)) =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := hperp
  have heq := hd.congr_of_eventuallyEq hequal.symm
  have hz := heq.unique (hasDerivAt_const s (0 : ℝ))
  simp only [Pi.sub_apply, inner_sub_left] at hz ⊢
  linarith
-- END READER differentiate_normal_foot

/-- A shape estimate on the normal displacement and an angle estimate for
two genuine orthogonal tangent projections yield the operator norm of the
error in the nearest-point differential. -/
-- BEGIN READER projection_error_from_normal_identity
theorem projection_error_from_normal_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T S : Submodule ℝ E) [T.HasOrthogonalProjection]
    [S.HasOrthogonalProjection] (D A : E →L[ℝ] E) {η δ : ℝ} (hη : η < 1)
    (hA : ‖A‖ ≤ η) (hangle : ‖T.starProjection - S.starProjection‖ ≤ δ)
    (hshape : D - A.comp D = T.starProjection) :
    ‖D - S.starProjection‖ ≤ η / (1 - η) + δ := by
  have hη₀ := (norm_nonneg A).trans hA
  have hAD := (A.opNorm_comp_le D).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg D))
  have hD : ‖D‖ ≤ 1 / (1 - η) := by
    have htri := norm_le_norm_sub_add D (A.comp D)
    rw [hshape] at htri
    apply (le_div_iff₀ (sub_pos.mpr hη)).mpr
    nlinarith [T.starProjection_norm_le]
  have hdiff : D - T.starProjection = A.comp D := by rw [← hshape]; abel
  have he := hAD.trans (mul_le_mul_of_nonneg_left hD hη₀)
  have halg : η * (1 / (1 - η)) = η / (1 - η) := by ring
  rw [halg] at he
  calc
    ‖D - S.starProjection‖ =
        ‖(D - T.starProjection) + (T.starProjection - S.starProjection)‖ := by congr 1; abel
    _ ≤ ‖D - T.starProjection‖ + ‖T.starProjection - S.starProjection‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (hdiff ▸ he) hangle
-- END READER projection_error_from_normal_identity

end RicciFlow.Geometrization.NearestParabola

#print axioms RicciFlow.Geometrization.NearestParabola.distance_squared
#print axioms RicciFlow.Geometrization.NearestParabola.unique_foot_on_normal
#print axioms RicciFlow.Geometrization.NearestParabola.foot_on_horizontal_line
#print axioms RicciFlow.Geometrization.NearestParabola.foot_derivative_below_focal
#print axioms RicciFlow.Geometrization.NearestParabola.focal_foot_not_differentiable
#print axioms RicciFlow.Geometrization.NearestParabola.two_feet_above_focal
#print axioms RicciFlow.Geometrization.NearestParabola.differentiate_normal_foot
#print axioms RicciFlow.Geometrization.NearestParabola.projection_error_from_normal_identity
