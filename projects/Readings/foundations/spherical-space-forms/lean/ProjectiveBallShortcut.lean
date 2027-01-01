/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RoundQuotientBallDistances
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceFormCovering

/-! # Shorter routes on the round real projective three-space -/

noncomputable section
set_option autoImplicit false
open Metric InnerProductGeometry Set Real
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.ProjectiveThreeSpace

local notation "A" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : A) 1

private local instance : Fact (Module.finrank ℝ A = 3 + 1) := ⟨by simp⟩

/-- The actual quotient arising from the subgroup consisting of the identity
and the antipodal linear isometry of Euclidean four-space. -/
abbrev antipodalQuotient : RoundSphereQuotient A 3 :=
  roundSphereQuotientOfSphericalSpaceFormGroup Topology.SphericalSpaceFormGroup.antipodal

private def antipodalDeck : antipodalQuotient.Γ :=
  ⟨LinearIsometryEquiv.neg ℝ, Or.inr rfl⟩

private theorem neg_deck_apply (y : S) : (antipodalDeck • y : S).val = -y.val := by
  change (LinearIsometryEquiv.neg ℝ) y.val = _
  rfl

private theorem deck_cases (γ : antipodalQuotient.Γ) : γ = 1 ∨ γ = antipodalDeck := by
  have h : (γ.val = 1 ∨ γ.val = LinearIsometryEquiv.neg ℝ) := γ.property
  exact h.imp Subtype.ext Subtype.ext

/-- Projective two-point distance on the actual antipodal quotient is the
smaller of the angle and its supplement. -/
theorem antipodal_edist_eq_min_angle (u v : S) :
    riemannianEDistOf antipodalQuotient.gQuot (antipodalQuotient.proj u)
      (antipodalQuotient.proj v) =
        ENNReal.ofReal (min (angle u.val v.val) (Real.pi - angle u.val v.val)) := by
  let f (γ : antipodalQuotient.Γ) := ENNReal.ofReal (angle u.val (γ • v : S).val)
  have h1 : f 1 = ENNReal.ofReal (angle u.val v.val) := by simp [f]
  have hn : f antipodalDeck = ENNReal.ofReal (Real.pi - angle u.val v.val) := by
    simp only [f, neg_deck_apply, angle_neg_right]
  rw [antipodalQuotient.edist_proj_eq_iInf_angle (by decide)]
  change (⨅ γ, f γ) = _
  rcases le_total (angle u.val v.val) (Real.pi - angle u.val v.val) with h | h
  · rw [min_eq_left h]
    apply le_antisymm ((iInf_le f 1).trans_eq h1)
    apply le_iInf
    intro γ
    rcases deck_cases γ with rfl | rfl
    · exact h1.ge
    · exact (ENNReal.ofReal_le_ofReal h).trans_eq hn.symm
  · rw [min_eq_right h]
    apply le_antisymm ((iInf_le f antipodalDeck).trans_eq hn)
    apply le_iInf
    intro γ
    rcases deck_cases γ with rfl | rfl
    · exact (ENNReal.ofReal_le_ofReal h).trans_eq h1.symm
    · exact hn.ge
-- End of antipodal_edist_eq_min_angle

private theorem antipodal_displacement (x : S) {γ : antipodalQuotient.Γ} (hγ : γ ≠ 1) :
    angle x.val (γ • x : S).val = Real.pi := by
  rcases deck_cases γ with hid | rfl
  · exact (hγ hid).elim
  · rw [neg_deck_apply, angle_self_neg_of_nonzero (ne_zero_of_mem_unit_sphere x)]

/-- At every center the open ball projects injectively exactly for radii at
most π/2, including the open hemisphere at the endpoint. -/
theorem antipodal_injOn_ball_iff (x : S) (r : ℝ) :
    InjOn antipodalQuotient.proj {y : S | angle x.val y.val < r} ↔ r ≤ Real.pi / 2 := by
  rw [antipodalQuotient.injOn_round_ball_iff]
  constructor
  · intro h
    have hne : antipodalDeck ≠ 1 := by
      intro hid
      have hsmul : antipodalDeck • x = x := by rw [hid, one_smul]
      have hval := congrArg (fun z : S => z.val) hsmul
      exact ne_neg_of_mem_unit_sphere ℝ x
        (Subtype.ext ((neg_deck_apply x).symm.trans hval).symm)
    have hh := h antipodalDeck hne
    rw [antipodal_displacement x hne] at hh
    linarith
  · intro hr γ hγ
    rw [antipodal_displacement x hγ]
    linarith
-- End of antipodal_injOn_ball_iff

/-- At every mark of real projective three-space there are two points at
angular distance q from the mark whose chosen lifts have distance 2q but
whose ambient quotient distance is π−2q, for π/4 < q < π/2. -/
theorem exists_antipodal_shortcut_pair (x : S) {q : ℝ}
    (hqlo : Real.pi / 4 < q) (hqhi : q < Real.pi / 2) :
    ∃ u v : S, angle x.val u.val = q ∧ angle x.val v.val = q ∧
      riemannianEDistOf (roundMetric (E := A) (n := 3)) u v = ENNReal.ofReal (2 * q) ∧
      riemannianEDistOf antipodalQuotient.gQuot (antipodalQuotient.proj u)
        (antipodalQuotient.proj v) = ENNReal.ofReal (Real.pi - 2 * q) := by
  let : ConnectedSpace S := by
    apply Subtype.connectedSpace
    apply isConnected_sphere
    · exact Module.one_lt_rank_of_one_lt_finrank (by simp)
    · norm_num
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨by simp⟩
  let g := roundMetric (E := A) (n := 3)
  have hd (y z : S) : (riemannianEDistOf g y z).toReal = angle y.val z.val := by
    rw [riemannianEDistOf_roundMetric_eq_angle (n := 3) (by decide),
      ENNReal.toReal_ofReal (angle_nonneg _ _)]
  obtain ⟨c, hc0, _, _, _, _, hdist⟩ :=
    exists_unitSpeed_minimizing_geodesic_of_complete g (RiemannianMetricComplete.of_compact g)
      x (-x) (ne_neg_of_mem_unit_sphere ℝ x)
  simp only [hd, coe_neg_sphere, angle_self_neg_of_nonzero (ne_zero_of_mem_unit_sphere x)] at hdist
  have hfrom (t : ℝ) (ht : t ∈ Icc 0 Real.pi) : angle x.val (c t).val = t := by
    have h := hdist 0 ⟨le_rfl, Real.pi_pos.le⟩ t ht
    simpa only [hc0, zero_sub, abs_neg, abs_of_nonneg ht.1] using h
  have hq : q ∈ Icc 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hother : Real.pi - q ∈ Icc 0 Real.pi := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have huv : angle (-c (Real.pi - q) : S).val (c q).val = 2 * q := by
    rw [coe_neg_sphere, angle_neg_left, hdist _ hother _ hq, abs_of_nonneg (by linarith)]
    ring
  refine ⟨-c (Real.pi - q), c q, ?_, hfrom q hq, ?_, ?_⟩
  · rw [coe_neg_sphere, angle_neg_right, hfrom _ hother]
    ring
  · rw [riemannianEDistOf_roundMetric_eq_angle (n := 3) (by decide), huv]
  · rw [antipodal_edist_eq_min_angle, huv, min_eq_right (by linarith)]
-- End of exists_antipodal_shortcut_pair

/-- The sharp ambient pairwise distance-preservation radius is π/4 at every
center of the unit real projective three-space. -/
theorem antipodal_ambient_distance_on_ball_iff (x : S) (r : ℝ) :
    (∀ u v : S, angle x.val u.val < r → angle x.val v.val < r →
      riemannianEDistOf antipodalQuotient.gQuot (antipodalQuotient.proj u)
        (antipodalQuotient.proj v) = riemannianEDistOf (roundMetric (E := A) (n := 3)) u v)
      ↔ r ≤ Real.pi / 4 := by
  constructor
  · intro h
    by_contra! hlarge
    obtain ⟨q, hqlo, hqhi⟩ := exists_between
      (lt_min hlarge (by linarith [Real.pi_pos] : Real.pi / 4 < Real.pi / 2))
    obtain ⟨u, v, hu, hv, hup, hdown⟩ :=
      exists_antipodal_shortcut_pair x hqlo (lt_of_lt_of_le hqhi (min_le_right ..))
    have hqr := lt_of_lt_of_le hqhi (min_le_left ..)
    have heq := h u v (hu.trans_lt hqr) (hv.trans_lt hqr)
    rw [hup, hdown] at heq
    have hqpos : 0 < 2 * q := by linarith [Real.pi_pos]
    exact (ne_of_lt ((ENNReal.ofReal_lt_ofReal_iff hqpos).mpr (by linarith))) heq
  · intro hr u v hu hv
    apply antipodalQuotient.edist_proj_eq_on_quarter_ball x r _ u v hu hv
    intro γ hγ
    rw [antipodal_displacement x hγ]
    linarith
-- End of antipodal_ambient_distance_on_ball_iff

end DifferentialGeometry.Geometry.ProjectiveThreeSpace
