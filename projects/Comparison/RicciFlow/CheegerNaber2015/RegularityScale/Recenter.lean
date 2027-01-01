/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Threshold

/-!
# Recentring a ball of controlled curvature

Shrinking by the distance between two centers yields the one-Lipschitz
bound, including at the boundary of the regular locus.
-/

noncomputable section
open Set
open scoped ENNReal

namespace DifferentialGeometry.RegularityScale

variable {X : Type*} {d : X → X → ℝ≥0∞} {R : Set X} {K : X → ℝ}

theorem cappedRadius_sub_le (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hK : ∀ y, 0 ≤ K y) {x y : X} (hfin : d x y ≠ ⊤) :
    cappedRadius d R K x - (d x y).toReal ≤ cappedRadius d R K y := by
  let s := cappedRadius d R K x
  let t := s - (d x y).toReal
  change t ≤ _
  by_cases ht : 0 ≤ t
  · apply Admissible.le_cappedRadius
    have hts : t ≤ s := sub_le_self _ ENNReal.toReal_nonneg
    refine ⟨ht, hts.trans (cappedRadius_le_one _ _ _ _), ?_⟩
    intro z hz
    have hsum : d x y + ENNReal.ofReal t = ENNReal.ofReal s := by
      conv_lhs => lhs; rw [← ENNReal.ofReal_toReal hfin]
      rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ht]
      congr 1
      dsimp [t]
      ring
    have hxz : d x z < ENNReal.ofReal s := (htri x y z).trans_lt <| hsum ▸
      ENNReal.add_lt_add_left hfin hz
    obtain ⟨hzR, hzK⟩ := (admissible_cappedRadius d R K hK x).2.2 z hxz
    exact ⟨hzR, (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hts 2) (hK z)).trans hzK⟩
  · exact (le_of_not_ge ht).trans (cappedRadius_nonneg _ _ _ _)

/-- The intrinsic distance between the radii is at most the distance between
centers, also for disconnected spaces carrying infinite distances. -/
theorem ofReal_abs_sub_cappedRadius_le (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hsym : ∀ x y, d x y = d y x) (hK : ∀ y, 0 ≤ K y) (x y : X) :
    ENNReal.ofReal |cappedRadius d R K x - cappedRadius d R K y| ≤ d x y := by
  by_cases hfin : d x y = ⊤
  · simp [hfin]
  have hfin' : d y x ≠ ⊤ := hsym x y ▸ hfin
  have h := cappedRadius_sub_le (R := R) htri hK hfin
  have h' := cappedRadius_sub_le (R := R) htri hK hfin'
  rw [← hsym x y] at h'
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem lipschitzWith_cappedRadius [PseudoEMetricSpace X] (R : Set X) (K : X → ℝ)
    (hK : ∀ y, 0 ≤ K y) : LipschitzWith 1 (cappedRadius edist R K) := by
  intro x y
  simpa [edist_dist, Real.dist_eq] using
    ofReal_abs_sub_cappedRadius_le (R := R) edist_triangle edist_comm hK x y

/-- The controlling inequality also holds at the center of a positive ball. -/
theorem curvature_le_inv_sq_cappedRadius (hK : ∀ y, 0 ≤ K y) {x : X} (hd : d x x = 0)
    (hx : 0 < cappedRadius d R K x) :
    K x ≤ 1 / cappedRadius d R K x ^ 2 := by
  have h := ((admissible_cappedRadius d R K hK x).2.2 x
    (hd ▸ ENNReal.ofReal_pos.mpr hx)).2
  exact (le_div_iff₀ (sq_pos_of_pos hx)).mpr (by rwa [mul_comm])

/-- A positive regular neighborhood with bounded curvature has positive radius. -/
theorem cappedRadius_pos_of_locally_bounded {x : X} {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (h : ∀ y, d x y < ENNReal.ofReal b → y ∈ R ∧ K y ≤ C) :
    0 < cappedRadius d R K x := by
  let t := min (min b 1) (1 / (C + 1))
  have ht : 0 < t := lt_min (lt_min hb zero_lt_one) (by positivity)
  have htb : t ≤ b := (min_le_left _ _).trans (min_le_left _ _)
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hprod : t * (C + 1) ≤ 1 := (le_div_iff₀ (by positivity : 0 < C + 1)).mp (min_le_right _ _)
  apply ht.trans_le (Admissible.le_cappedRadius _)
  refine ⟨ht.le, ht1, fun y hy => ?_⟩
  obtain ⟨hyR, hyK⟩ := h y (hy.trans_le (ENNReal.ofReal_le_ofReal htb))
  refine ⟨hyR, (mul_le_mul_of_nonneg_left hyK (sq_nonneg _)).trans ?_⟩
  have hsq : t ^ 2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  nlinarith [mul_le_mul_of_nonneg_right hsq hC]

end DifferentialGeometry.RegularityScale
