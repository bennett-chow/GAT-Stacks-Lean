/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.LinkApproximation

/-! Canonical angular links and the chord distance on the unit section of a split cone. -/

noncomputable section

open Set WithLp

namespace Metric

/-- The same link with its distance truncated at π, as in the metric cone cosine law. -/
def AngularLink (Z : Type*) := Z

namespace AngularLink

variable {Z : Type*} [MetricSpace Z]

instance : MetricSpace (AngularLink Z) := by
  change MetricSpace Z
  apply MetricSpace.ofDistTopology (fun z w : Z => min Real.pi (dist z w))
  · intro z; simp [Real.pi_pos.le]
  · intro z w; rw [dist_comm]
  · intro x y z
    by_cases h₁ : Real.pi ≤ dist x y
    · rw [min_eq_left h₁]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min Real.pi_pos.le dist_nonneg))
    by_cases h₂ : Real.pi ≤ dist y z
    · rw [min_eq_left h₂]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min Real.pi_pos.le dist_nonneg))
    rw [min_eq_right (le_of_not_ge h₁), min_eq_right (le_of_not_ge h₂)]
    exact (min_le_right _ _).trans (dist_triangle _ _ _)
  · intro s
    constructor
    · intro hs x hx
      obtain ⟨r, hr, h⟩ := isOpen_iff.mp hs x hx
      refine ⟨min r Real.pi, lt_min hr Real.pi_pos, fun y hy => h ?_⟩
      rcases lt_min_iff.mp hy with ⟨h₁, h₂⟩
      have hd : dist x y < Real.pi := (min_lt_iff.mp h₂).resolve_left (lt_irrefl _)
      rw [min_eq_right hd.le] at h₁
      exact (dist_comm y x).trans_lt h₁
    · intro hs
      refine isOpen_iff.mpr fun x hx => ?_
      obtain ⟨r, hr, h⟩ := hs x hx
      exact ⟨r, hr, fun y hy => h y ((min_le_right _ _).trans_lt (dist_comm y x ▸ hy))⟩
  · intro x y h
    rcases min_cases Real.pi (dist x y) with h' | h'
    · exact False.elim (Real.pi_pos.ne' (h'.1.symm.trans h))
    · exact dist_eq_zero.mp (h'.1.symm.trans h)

instance [CompactSpace Z] : CompactSpace (AngularLink Z) := inferInstanceAs (CompactSpace Z)

instance [Nonempty Z] : Nonempty (AngularLink Z) := inferInstanceAs (Nonempty Z)

/-- The canonical representative in the angular model. -/
def ofLink (z : Z) : AngularLink Z := z

/-- Forget distance truncation on the underlying points. -/
def toLink (z : AngularLink Z) : Z := z

theorem dist_eq (z w : AngularLink Z) : dist z w = min Real.pi (dist z.toLink w.toLink) := rfl

theorem diam_le_pi : diam (univ : Set (AngularLink Z)) ≤ Real.pi :=
  diam_le_of_forall_dist_le Real.pi_pos.le fun x _ y _ => by rw [dist_eq]; exact min_le_left _ _

end AngularLink

namespace EuclideanCone

/-- Truncating angular distances does not change any point or distance on the cone. -/
def angularLinkIsometry (Z : Type*) [MetricSpace Z] :
    EuclideanCone Z ≃ᵢ EuclideanCone (AngularLink Z) where
  toFun := mapLink AngularLink.ofLink
  invFun := mapLink AngularLink.toLink
  left_inv x := by cases x <;> rfl
  right_inv y := by cases y <;> rfl
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    cases x with
    | vertex =>
      change dist vertex (mapLink AngularLink.ofLink y) = dist vertex y
      simp
    | ray r z =>
      cases y with
      | vertex => rfl
      | ray t w =>
        change coneDistance (r.val, AngularLink.ofLink z) (t.val, AngularLink.ofLink w) =
          coneDistance (r.val, z) (t.val, w)
        change Real.sqrt (_ - _ * Real.cos (min Real.pi (min Real.pi (dist z w)))) = _
        rw [min_eq_right (min_le_left _ _)]
        rfl

end EuclideanCone

namespace SplitCone

variable {Z : Type*} [MetricSpace Z]

/-- Unit transverse directions are points in the closed unit ball of the original split cone. -/
def unitDirection (k : ℕ) (z : AngularLink Z) : SplitCone k Z :=
  toLp 2 (0, EuclideanCone.ray ⟨1, (zero_lt_one : (0 : ℝ) < 1)⟩ z.toLink)

@[simp] theorem dist_unitDirection_vertex (k : ℕ) (z : AngularLink Z) :
    dist (unitDirection k z) vertex = 1 :=
  (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by simp [dist_vertex_sq, unitDirection,
    EuclideanCone.radius])

theorem dist_unitDirection (k : ℕ) (z w : AngularLink Z) :
    dist (unitDirection k z) (unitDirection k w) = 2 * Real.sin (dist z w / 2) := by
  have ha : 0 ≤ dist z w / 2 := by positivity
  have hb : dist z w / 2 ≤ Real.pi := by
    rw [AngularLink.dist_eq]; linarith [min_le_left Real.pi (dist z.toLink w.toLink), Real.pi_pos]
  apply (sq_eq_sq₀ dist_nonneg
    (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi ha hb))).mp
  rw [prod_dist_sq_eq_of_L2]
  change dist (0 : EuclideanSpace ℝ (Fin k)) 0 ^ 2 +
    coneDistance (1, z.toLink) (1, w.toLink) ^ 2 = _
  rw [dist_self, zero_pow (by decide : 2 ≠ 0), zero_add,
    coneDistance_sq (x := (1, z.toLink)) (y := (1, w.toLink)) (by norm_num) (by norm_num)]
  change 1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * Real.cos (dist z w) = _
  have hc : Real.cos (dist z w) = 2 * Real.cos (dist z w / 2) ^ 2 - 1 := by
    convert Real.cos_two_mul (dist z w / 2) using 2
    ring
  rw [hc]
  nlinarith only [Real.sin_sq_add_cos_sq (dist z w / 2)]

/-- The angular metric of the link is bounded by π/2 times its ambient unit chord metric. -/
theorem angular_dist_le_unitDirection (k : ℕ) (z w : AngularLink Z) :
    dist z w ≤ Real.pi / 2 * dist (unitDirection k z) (unitDirection k w) := by
  rw [dist_unitDirection]
  have h := Real.mul_le_sin (x := dist z w / 2) (by positivity)
    (div_le_div_of_nonneg_right (by rw [AngularLink.dist_eq]; exact min_le_left _ _)
      (by norm_num))
  have hp := mul_le_mul_of_nonneg_left h Real.pi_pos.le
  field_simp at hp
  linarith

end SplitCone
end Metric
