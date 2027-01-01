/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevVaryingTargetJetBoundProof

/-! # Child (DA) of the jet bound, proved: two-sided first derivative bounds

The statement is `VtjFirstDerivStatement` (`WeakBckwdsDevVaryingTargetJetBoundProof.lean`).
Eventually `Hⱼ` is within `1/4` of `δ` on `B̄(0, ρ)`, so `Hⱼ(y)(w, w) ∈ [¾|w|², (3/2)|w|²]`;
the pulled back diagonal `Hⱼ(Aⱼ z)(DAⱼ u, DAⱼ u)` is within `λ/2` of `h(z, u, u)` on
`K × B̄ × B̄`, and `λ|u|² ≤ h(z, u, u) ≤ Λ` there (`h` is continuous on a compact set).
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology

namespace RicciFlow.Bamler.Structure

namespace VtjJet

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A lower bound on unit vectors is a lower bound everywhere. -/
theorem low_of_unit (T : X →L[ℝ] Y) {c : ℝ} (hc : ∀ u : X, ‖u‖ = 1 → c ≤ ‖T u‖) (u : X) :
    c * ‖u‖ ≤ ‖T u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have h1 := hc (‖u‖⁻¹ • u) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  rw [map_smul, norm_smul, norm_inv, norm_norm] at h1
  calc c * ‖u‖ ≤ (‖u‖⁻¹ * ‖T u‖) * ‖u‖ := by gcongr
    _ = ‖T u‖ := by field_simp

/-- `t² ≤ Q` gives `t ≤ max 1 Q`. -/
theorem le_of_sq_le {t Q : ℝ} (ht : 0 ≤ t) (h : t ^ 2 ≤ Q) : t ≤ max 1 Q := by
  rcases le_or_gt t 1 with h1 | h1
  · exact h1.trans (le_max_left _ _)
  · refine le_trans ?_ (h.trans (le_max_right _ _))
    nlinarith

/-- `a ≤ t²` gives `min 1 a ≤ t`. -/
theorem ge_of_sq_ge {t a : ℝ} (ht : 0 ≤ t) (h : a ≤ t ^ 2) : min 1 a ≤ t := by
  rcases le_or_gt 1 t with h1 | h1
  · exact (min_le_left _ _).trans h1
  · refine (min_le_right _ _).trans (h.trans ?_)
    nlinarith

end VtjJet

/-- **Child (DA), proved.** -/
theorem vtjFirstDeriv : VtjFirstDerivStatement := by
  intro n A H h K W ρ hK hW hKW hA hmap hH hHδ hh hpos hconv
  obtain ⟨lam, hlam, hlow⟩ := hpos
  set S := K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) with hS
  have hSc : IsCompact S := hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hhc : ContinuousOn h S := fun q hq => (hh q hq).continuousAt.continuousWithinAt
  obtain ⟨Λ, hΛ⟩ := hSc.exists_bound_of_continuousOn hhc
  set Q : ℝ := 4 / 3 * (Λ + lam / 2) with hQ
  refine ⟨max 1 Q, min 1 (lam / 3), lt_min one_pos (by positivity), ?_⟩
  obtain ⟨k0, hk0⟩ := hconv 0 (lam / 2) (half_pos hlam)
  have hG := weakBckwdsDevVaryingTargetOperatorJet n H ρ hH hHδ 0 (1 / 4) (by norm_num)
  filter_upwards [eventually_ge_atTop k0, hG, hmap] with j hj hGj hmj z hz
  have hzW := hKW hz
  have hAz := hmj hzW
  have hH0 : ‖H j (A j z) - vttDelta n‖ ≤ 1 / 4 := by
    have h0 := hGj _ hAz
    rwa [norm_iteratedFDeriv_zero] at h0
  -- the diagonal estimates for `‖u‖ ≤ 1`
  have hdiag : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ ≤ 1 →
      |H j (A j z) (fderiv ℝ (A j) z u) (fderiv ℝ (A j) z u) - h (z, u, u)| ≤ lam / 2 := by
    intro u hu
    have hq : (z, u, u) ∈ S := ⟨hz, mem_closedBall_zero_iff.2 hu, mem_closedBall_zero_iff.2 hu⟩
    have h1 := hk0 j hj 0 le_rfl (z, u, u) hq
    unfold mapDerivNorm at h1
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  refine ⟨?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm (zero_le_one.trans (le_max_left _ _))
      fun u hu => ?_
    have h1 := abs_le.1 (hdiag u hu.le)
    have hq : (z, u, u) ∈ S :=
      ⟨hz, mem_closedBall_zero_iff.2 hu.le, mem_closedBall_zero_iff.2 hu.le⟩
    have h2 := (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hΛ _ hq))).2
    have h3 := (VtjJet.quad_near _ hH0 (fderiv ℝ (A j) z u)).1
    refine VtjJet.le_of_sq_le (norm_nonneg _) ?_
    rw [hQ]
    linarith
  · refine VtjJet.low_of_unit _ fun u hu => ?_
    have h1 := abs_le.1 (hdiag u hu.le)
    have h2 := hlow z hz u
    rw [hu, one_pow, mul_one] at h2
    have h3 := (VtjJet.quad_near _ hH0 (fderiv ℝ (A j) z u)).2
    refine VtjJet.ge_of_sq_ge (norm_nonneg _) ?_
    linarith

end RicciFlow.Bamler.Structure
