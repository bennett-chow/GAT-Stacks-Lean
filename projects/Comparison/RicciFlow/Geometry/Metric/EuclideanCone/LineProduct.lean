/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.TwoTips
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.L2Product

/-! Splitting in the direction connecting two distinct tips by a global isometry. -/

noncomputable section

open WithLp Set

namespace Metric.ConeDilations

variable {X : Type*} [MetricSpace X] {p q : X}

/-- The metric hyperplane perpendicular to the two tips through the first tip. -/
def transverseSet (p q : X) : Set X := {x | axialCoordinate p q x = 0}

theorem isClosed_transverseSet (p q : X) : IsClosed (transverseSet p q) := by
  apply isClosed_eq _ continuous_const
  unfold axialCoordinate
  fun_prop

/-- Distinct tips split off a genuine metric line from the actual space, without
a curvature or regularity hypothesis. The transverse factor has the subspace distance. -/
def lineProductIsometry (P : ConeDilations p) (Q : ConeDilations q) (hpq : p ≠ q) :
    WithLp 2 (ℝ × transverseSet p q) ≃ᵢ X := by
  let d := dist p q
  have hd : 0 < d := dist_pos.mpr hpq
  let f : WithLp 2 (ℝ × transverseSet p q) → X := fun x => translate P Q (x.fst / d) x.snd.val
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    change dist (translate P Q (x.fst / d) x.snd.val) (translate P Q (y.fst / d) y.snd.val) ^ 2 = _
    rw [dist_sq_translate_translate, prod_dist_sq_eq_of_L2]
    have hx : axialCoordinate p q x.snd.val = 0 := x.snd.property
    have hy : axialCoordinate p q y.snd.val = 0 := y.snd.property
    rw [hx, hy, Real.dist_eq, sq_abs]
    change dist x.snd.val y.snd.val ^ 2 + 2 * _ * (0 - 0) + _ * d ^ 2 =
      (x.fst - y.fst) ^ 2 + dist x.snd.val y.snd.val ^ 2
    field_simp [hd.ne']
    ring
  have hs : Function.Surjective f := by
    intro x
    let t := axialCoordinate p q x / d ^ 2
    have ht : t * d ^ 2 = axialCoordinate p q x := div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')
    let z := translate P Q (-t) x
    have hz : z ∈ transverseSet p q := by
      change axialCoordinate p q (translate P Q (-t) x) = 0
      rw [axialCoordinate_translate]
      change axialCoordinate p q x + -t * d ^ 2 = 0
      linarith
    refine ⟨toLp 2 (t * d, ⟨z, hz⟩), ?_⟩
    change translate P Q (t * d / d) (translate P Q (-t) x) = x
    rw [mul_div_cancel_right₀ t hd.ne', translate_add, add_neg_cancel, translate_zero]
  exact ⟨Equiv.ofBijective f ⟨hi.injective, hs⟩, hi⟩

@[simp] theorem lineProductIsometry_apply (P : ConeDilations p) (Q : ConeDilations q)
    (hpq : p ≠ q) (x : WithLp 2 (ℝ × transverseSet p q)) :
    lineProductIsometry P Q hpq x = translate P Q (x.fst / dist p q) x.snd.val := rfl

end Metric.ConeDilations
