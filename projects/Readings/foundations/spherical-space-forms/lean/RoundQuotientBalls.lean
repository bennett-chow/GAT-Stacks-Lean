/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import AngularDistance
import DifferentialGeometry.Geometry.Geodesic.Ray
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.DeckCovering
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-! # How far a ball about a lift projects injectively -/

noncomputable section
set_option autoImplicit false

namespace DifferentialGeometry.Geometry.RoundSphereQuotient

open Metric Set InnerProductGeometry
open scoped Manifold ContDiff ENNReal

local notation "A" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : A) 1

private local instance : Fact (Module.finrank ℝ A = 3 + 1) := ⟨by simp⟩

private theorem angle_smul (D : RoundSphereQuotient A 3) (γ : D.Γ) (x y : S) :
    angle (γ • x : S).val (γ • y : S).val = angle x.val y.val := by
  change angle ((D.ρ γ) x.val) ((D.ρ γ) y.val) = _
  exact (D.ρ γ).toLinearIsometry.angle_map _ _

/-- A minimizing arc supplies an intrinsic angular midpoint, including
the case of antipodal endpoints. -/
theorem exists_angular_midpoint (x y : S) :
    ∃ z : S, angle x.val z.val = angle x.val y.val / 2 ∧
      angle y.val z.val = angle x.val y.val / 2 := by
  by_cases hxy : x = y
  · subst y
    exact ⟨x, by simp [angle_self (ne_zero_of_mem_unit_sphere x)],
      by simp [angle_self (ne_zero_of_mem_unit_sphere x)]⟩
  let : ConnectedSpace S := by
    apply Subtype.connectedSpace
    apply isConnected_sphere
    · exact Module.one_lt_rank_of_one_lt_finrank (by simp)
    · norm_num
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨by simp⟩
  let g := roundMetric (E := A) (n := 3)
  have hd (u v : S) : (riemannianEDistOf g u v).toReal = angle u.val v.val := by
    rw [riemannianEDistOf_roundMetric_eq_angle (n := 3) (by decide),
      ENNReal.toReal_ofReal (angle_nonneg _ _)]
  obtain ⟨c, h0, he, _, _, _, hiso⟩ :=
    exists_unitSpeed_minimizing_geodesic_of_complete g (RiemannianMetricComplete.of_compact g)
      x y hxy
  simp only [hd] at he hiso
  let L := angle x.val y.val
  have hL : 0 ≤ L := angle_nonneg _ _
  have hhalf : L / 2 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  refine ⟨c (L / 2), ?_, ?_⟩
  · have h := hiso 0 ⟨le_rfl, hL⟩ (L / 2) hhalf
    simpa [h0, zero_sub, abs_neg, abs_of_nonneg hhalf.1] using h
  · have h := hiso L ⟨hL, le_rfl⟩ (L / 2) hhalf
    rw [show c L = y from he, abs_of_nonneg (by linarith : 0 ≤ L - L / 2)] at h
    exact h.trans (by ring)
-- End of exists_angular_midpoint

/-- The quotient projection is injective on the open intrinsic ball precisely
when all nonidentity copies of the center are at least twice the radius away. -/
theorem injOn_round_ball_iff (D : RoundSphereQuotient A 3) (x : S) (r : ℝ) :
    Set.InjOn D.proj {y : S | angle x.val y.val < r} ↔
      ∀ γ : D.Γ, γ ≠ 1 → 2 * r ≤ angle x.val (γ • x : S).val := by
  constructor
  · intro hinj γ hγ
    by_contra! hsmall
    obtain ⟨y, hxy, hγy⟩ := exists_angular_midpoint x (γ • x)
    have hback : angle x.val (γ⁻¹ • y : S).val = angle (γ • x : S).val y.val := by
      simpa only [smul_inv_smul] using (angle_smul D γ x (γ⁻¹ • y)).symm
    have he : γ⁻¹ • y = y := hinj (x₁ := γ⁻¹ • y) (x₂ := y)
      (show angle x.val (γ⁻¹ • y : S).val < r by rw [hback, hγy]; linarith)
      (show angle x.val y.val < r by rw [hxy]; linarith) (D.proj_smul γ⁻¹ y)
    exact hγ (inv_eq_one.mp (D.action_free γ⁻¹ y he))
  · intro hsep u hu v hv huv
    obtain ⟨γ, hγ⟩ := D.proj_eq_iff_mem_orbit.mp huv
    by_cases hid : γ = 1
    · simpa [hid] using hγ.symm
    have hγv : angle u.val (γ • x : S).val = angle v.val x.val := by
      simpa only [hγ] using angle_smul D γ v x
    have h := angle_le_angle_add_angle x.val u.val (γ • x : S).val
    rw [hγv, angle_comm v.val x.val] at h
    exact False.elim ((not_lt_of_ge (hsep γ hid)) (by
      change angle x.val u.val < r at hu
      change angle x.val v.val < r at hv
      linarith))
-- End of injOn_round_ball_iff

/-- In the ball of one quarter the deck spacing, the unshifted lift of a
second point is closer than every nontrivial translate. -/
theorem closest_lift_on_quarter_ball (D : RoundSphereQuotient A 3) (x : S) (r : ℝ)
    (hsep : ∀ γ : D.Γ, γ ≠ 1 → 4 * r ≤ angle x.val (γ • x : S).val)
    (u v : S) (hu : angle x.val u.val < r) (hv : angle x.val v.val < r)
    (γ : D.Γ) (hγ : γ ≠ 1) :
    angle u.val v.val < angle u.val (γ • v : S).val := by
  have h₁ := angle_le_angle_add_angle u.val x.val v.val
  have h₂ := angle_le_angle_add_angle x.val u.val (γ • x : S).val
  have h₃ := angle_le_angle_add_angle u.val (γ • v : S).val (γ • x : S).val
  rw [angle_smul D γ v x, angle_comm v.val x.val] at h₃
  rw [angle_comm u.val x.val] at h₁
  linarith [hsep γ hγ]
-- End of closest_lift_on_quarter_ball

end DifferentialGeometry.Geometry.RoundSphereQuotient
