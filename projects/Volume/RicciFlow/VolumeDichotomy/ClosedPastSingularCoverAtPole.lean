/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastRecenterStarCover

/-! # The closed-limit singular dimension from terminal-pole covering estimates

The quantitative geometric premise is Bamler III, v2, Theorem 15.28(a),
`Thm_SS_dimension_bound_limit_a` with dimension four and Δ = 4.
The original full - flow P - star balls may include the terminal time as a center. -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow
open scoped NNReal ENNReal Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {h : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h)

/-- Testing a fixed terminal pole on every backwards window suffices for the
native star - Minkowski dimension. Both the flow and the set of strict - past
points are retained. The constant may depend on the base time and exponent. -/
theorem closedPast_starMinkowskiDim_le_of_pole_covers
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H) (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩)
    (S : Set (closedLimitStrictPast Q full).SpaceTime) (n : ℝ≥0)
    (hcov : ∀ (s : Iio h) (A d : ℝ≥0), n < d → ∃ K : ℝ, 0 < K ∧
      ∀ r : ℝ≥0, 0 < r → r < 1 → ∃ C : Finset Q.flow.SpaceTime,
        (closedPastOriginalPoint Q full '' (S ∩ closedPastPoleCoverWindow Q full p s A) ⊆
          ⋃ c ∈ C, Q.flow.starBall c r) ∧ (C.card : ℝ) ≤ K * (r : ℝ) ^ (-(d : ℝ))) :
    (closedLimitStrictPast Q full).starMinkowskiDim S ≤ n := by
  apply starMinkowskiDim_le_of_local_power_covers
  intro x A Tm Tp hb d hd
  obtain ⟨B, hB⟩ := exists_closedPastPoleCoverWindow_of_neighborhood Q full hH p x A Tm Tp hb
  obtain ⟨K, hK, hcovers⟩ := hcov ⟨(x.time : ℝ) - Tm, hb⟩ B d hd
  let F := closedLimitStrictPast Q full
  let U := S ∩ F.parabolicNeighborhood x A Tm Tp hb
  refine ⟨K * ((2 : ℝ) ^ (d : ℝ)), mul_pos hK (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ≥0) < 1 from one_pos)] with r hr
  have hr2 : 0 < r / 2 := half_pos hr.1
  obtain ⟨C, hC, hcount⟩ := hcovers (r / 2) hr2 ((half_le_self hr.1.le).trans_lt hr.2)
  obtain ⟨D, hD, _, hdcov⟩ := exists_closedPast_recentered_cover Q full U (r / 2) C
    ((image_mono (inter_subset_inter_right S hB)).trans hC)
  refine ⟨D, fun y _ => (sub_le_self _ (NNReal.coe_nonneg _)).trans_lt y.time.2, ?_, ?_⟩
  · have heq : 2 * (r / 2) = r := by rw [mul_comm, div_mul_cancel₀ _ (by norm_num)]
    simpa only [heq] using hdcov
  · apply (show (D.card : ℝ) ≤ C.card by exact_mod_cast hD).trans
    apply hcount.trans_eq
    rw [NNReal.coe_div, NNReal.coe_ofNat, Real.div_rpow r.coe_nonneg (by norm_num),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
    ring

/-- The critical exponent for the four-dimensional singular complement is
two, with the time direction counted twice. -/
theorem closedPast_singularDimension_of_pole_covers
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H) (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩)
    (hcov : let F := closedLimitStrictPast Q full
      ∀ (s : Iio h) (A d : ℝ≥0), 2 < d → ∃ K : ℝ, 0 < K ∧
        ∀ r : ℝ≥0, 0 < r → r < 1 → ∃ C : Finset Q.flow.SpaceTime,
          (closedPastOriginalPoint Q full '' ({w | ¬F.HasLocalDimension w 4} ∩
            closedPastPoleCoverWindow Q full p s A) ⊆ ⋃ c ∈ C, Q.flow.starBall c r) ∧
            (C.card : ℝ) ≤ K * (r : ℝ) ^ (-(d : ℝ))) :
    (closedLimitStrictPast Q full).starMinkowskiDim
      {w | ¬(closedLimitStrictPast Q full).HasLocalDimension w 4} ≤ 2 := by
  exact closedPast_starMinkowskiDim_le_of_pole_covers Q full hH p _ 2 hcov

end RicciFlow.VolumeDichotomy
