/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalLimitWindowVolume
import RicciFlow.Bamler.MetricFlow.RestrictionTopology

/-! # Terminal P-star balls in a genuine strict-past comparison window

Restriction preserves the actual kernels, hence P-star membership. An actual
H-center moves a terminal ball into an earlier-center ball in the open window
where the original smooth volume-transfer theorem applies.
-/
noncomputable section
open Set Bamler Bamler.MetricFlow
open scoped ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- P-star membership is unchanged under the canonical time-restriction inclusion. -/
theorem mem_parabolicNeighborhood_restrict_iff {I J : Set ℝ} (F : MetricFlow.{u} I)
    (hJI : J ⊆ I) (x y : (F.restrict hJI).SpaceTime)
    (A Tm Tp : ℝ≥0) (hb : (x.time : ℝ) - Tm ∈ J) :
    y ∈ (F.restrict hJI).parabolicNeighborhood x A Tm Tp hb ↔
      (F.restrictSpaceTimeEquiv hJI y).val ∈ F.parabolicNeighborhood
        (F.restrictSpaceTimeEquiv hJI x).val A Tm Tp (hJI hb) := by
  rfl

/-- Equal-radius P-star balls use the same actual kernels after time restriction. -/
theorem mem_parabolicBall_restrict_iff {I J : Set ℝ} (F : MetricFlow.{u} I)
    (hJI : J ⊆ I) (x y : (F.restrict hJI).SpaceTime)
    (r : ℝ≥0) (hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ J) :
    y ∈ (F.restrict hJI).parabolicBall x r hb ↔
      (F.restrictSpaceTimeEquiv hJI y).val ∈ F.parabolicBall
        (F.restrictSpaceTimeEquiv hJI x).val r (hJI hb) :=
  mem_parabolicNeighborhood_restrict_iff F hJI x y r (r ^ 2) (r ^ 2) hb

/-- A terminal ball can be tested on a genuine earlier-center ball in the open
window. Both the doubled-radius base and its volume-transfer enlargement are
retained. The assertion concerns strict-past points, not a terminal chart. -/
theorem exists_terminal_parabolicBall_window_recenter {h : ℝ}
    (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h)
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩)
    {r : ℝ≥0} (hr : 0 < r) :
    let T : Q.times := ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩
    let X : Q.flow.SpaceTime := ⟨T, p⟩
    let hb : (X.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Q.times :=
      full.ge (mem_Iic.mpr (sub_le_self _ (r ^ 2).coe_nonneg))
    let J := Q.times ∩ Ioo (h - 18 * (r : ℝ) ^ 2) h
    let F := Q.flow.restrict (inter_subset_left : J ⊆ Q.times)
    ∃ z : F.SpaceTime,
      ∃ hb₂ : (z.time : ℝ) - ((2 * r) ^ 2 : ℝ≥0) ∈ J,
      ∃ _hb₄ : (z.time : ℝ) - ((4 * r) ^ 2 : ℝ≥0) ∈ J,
        (∀ y : F.SpaceTime,
          (Q.flow.restrictSpaceTimeEquiv inter_subset_left y).val ∈
            Q.flow.parabolicBall X r hb → y ∈ F.parabolicBall z (2 * r) hb₂) ∧
        Q.flow.IsHCenter H
          (Q.flow.restrictSpaceTimeEquiv inter_subset_left z).val.time T
          (show (z.time : ℝ) ≤ h from z.time.2.2.2.le) p z.point := by
  intro T X hb J F
  obtain ⟨s, hsh, z, hmargin, hz, hm⟩ :=
    exists_earlier_hCenter_mem_terminal_parabolicBall Q full hH p hr
  have hsz : (s : ℝ) ∈ J :=
    ⟨s.2, by constructor <;> nlinarith [((4 * r) ^ 2).coe_nonneg]⟩
  let zJ : F.SpaceTime := ⟨⟨s, hsz⟩, z⟩
  have hbase (k : ℝ≥0) (hk : k ≤ 4 * r) :
      (zJ.time : ℝ) - (k ^ 2 : ℝ≥0) ∈ J := by
    have hsq : (k : ℝ) ^ 2 ≤ (4 * (r : ℝ)) ^ 2 := by
      exact_mod_cast pow_le_pow_left₀ (show 0 ≤ k from bot_le) hk 2
    refine ⟨full.ge (mem_Iic.mpr ?_), ?_, ?_⟩
    · exact (sub_le_self _ (k ^ 2).coe_nonneg).trans hsh.le
    · dsimp only [zJ]
      push_cast at hmargin ⊢
      nlinarith
    · exact (sub_le_self _ (k ^ 2).coe_nonneg).trans_lt hsh
  have hb₂ := hbase (2 * r) (by nlinarith)
  have hb₄ := hbase (4 * r) le_rfl
  refine ⟨zJ, hb₂, hb₄, ?_, hz⟩
  intro y hy
  apply (mem_parabolicBall_restrict_iff Q.flow inter_subset_left zJ y (2 * r) hb₂).mpr
  exact Q.flow.parabolicBall_subset_reverse ⟨s, z⟩ X r hb
    (inter_subset_left hb₂) hm hy

end RicciFlow.VolumeDichotomy
