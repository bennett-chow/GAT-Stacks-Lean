/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.LengthSpace
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Connected.Clopen

/-! # Properness of a complete locally compact length space

For a fixed center, the radii with compact closed balls form an open and
closed set. A near-minimizing path places each slightly larger ball inside
a small thickening of the smaller one. Compact neighborhoods give openness,
and finite nets together with completeness give closedness. This is the
metric Hopf–Rinow theorem (Burago–Burago–Ivanov, Theorem 2.5.28).
-/
noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology NNReal
namespace Metric
variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- A point less than `a + δ` from a center is less than `δ` from its
closed radius-`a` ball. No geodesic or compactness is needed. -/
theorem exists_near_closedBall_of_isLengthSpace (h : IsLengthSpace X) (x y : X)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (hd : dist x y < a + δ) :
    ∃ z ∈ closedBall x a, dist y z < δ := by
  by_cases hy : dist x y ≤ a
  · exact ⟨y, mem_closedBall'.mpr hy, by simpa using hδ⟩
  let η := (a + δ - dist x y) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  let D := dist x y + η
  have hD : 0 < D := add_pos_of_nonneg_of_pos dist_nonneg hη
  have hDa : a ≤ D := by dsimp [D]; linarith
  have hDδ : D-a < δ := by dsimp [D, η]; linarith
  obtain ⟨γ,hγ⟩ := h.hasApproxMidpoints.exists_path_lipschitzWith x y hη
  let t : unitInterval := ⟨a/D, div_nonneg ha hD.le, (div_le_one hD).mpr hDa⟩
  have h₁ := hγ.dist_le_mul t 0
  have h₂ := hγ.dist_le_mul 1 t
  rw [γ.source, Real.toNNReal_of_nonneg hD.le] at h₁
  rw [γ.target, Real.toNNReal_of_nonneg hD.le] at h₂
  change dist (γ t) x ≤ D * |(t : ℝ) - 0| at h₁
  change dist y (γ t) ≤ D * |1 - (t : ℝ)| at h₂
  rw [sub_zero, abs_of_nonneg t.2.1] at h₁
  rw [abs_of_nonneg (sub_nonneg.mpr t.2.2)] at h₂
  have hmul : D * (t : ℝ) = a := by dsimp [t]; field_simp
  rw [hmul] at h₁
  rw [mul_sub, mul_one, hmul] at h₂
  exact ⟨γ t,h₁,h₂.trans_lt hDδ⟩

/-- A complete locally compact metric length space has compact closed balls. -/
theorem properSpace_of_complete_locallyCompact_length [LocallyCompactSpace X]
    (h : IsLengthSpace X) : ProperSpace X := by
  constructor
  intro o r
  let T : Set ℝ := {a | IsCompact (closedBall o a)}
  have hnonpos {a : ℝ} (ha : a ≤ 0) : a ∈ T := by
    apply (isCompact_singleton (x := o)).of_isClosed_subset isClosed_closedBall
    intro y hy
    exact mem_singleton_iff.mpr (dist_le_zero.mp ((mem_closedBall.mp hy).trans ha))
  have hopen : IsOpen T := Metric.isOpen_iff.mpr fun a ha => by
    by_cases hp : 0 ≤ a
    · obtain ⟨δ,hδ,hc⟩ := (show IsCompact (closedBall o a) from ha).exists_isCompact_cthickening
      refine ⟨δ, hδ, fun b hb => hc.of_isClosed_subset isClosed_closedBall ?_⟩
      intro y hy
      apply thickening_subset_cthickening δ (closedBall o a)
      apply mem_thickening_iff.mpr
      have hab : b < a+δ := by
        have hba := (abs_lt.mp (show |b-a| < δ from hb)).2
        linarith
      exact exists_near_closedBall_of_isLengthSpace h o y hp hδ
        ((mem_closedBall'.mp hy).trans_lt hab)
    · refine ⟨-a, by linarith, fun b hb => hnonpos ?_⟩
      have hba := (abs_lt.mp (show |b-a| < -a from hb)).2
      linarith
  have hclosed : IsClosed T := isClosed_of_closure_subset fun a ha => by
    by_cases hp : a ≤ 0
    · exact hnonpos hp
    have hapos := lt_of_not_ge hp
    apply isCompact_iff_totallyBounded_isComplete.mpr
    refine ⟨Metric.totallyBounded_iff.mpr ?_, isClosed_closedBall.isComplete⟩
    intro ε hε
    let δ := min (a/2) (ε/4)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    obtain ⟨b,hb,hba⟩ := Metric.mem_closure_iff.mp ha δ hδ
    have hab : |a-b| < δ := hba
    have hδa : δ ≤ a / 2 := min_le_left _ _
    have hδε : δ ≤ ε / 4 := min_le_right _ _
    have hbpos : 0 ≤ b := by linarith [(abs_lt.mp hab).2]
    have hab' : a < b + ε/2 := by linarith [(abs_lt.mp hab).2]
    obtain ⟨Z,hZ,hcover⟩ := Metric.totallyBounded_iff.mp
      (show IsCompact (closedBall o b) from hb).totallyBounded (ε/2) (by positivity)
    refine ⟨Z,hZ,?_⟩
    intro y hy
    obtain ⟨v,hv,hyv⟩ := exists_near_closedBall_of_isLengthSpace h o y hbpos
      (show 0 < ε/2 by positivity) ((mem_closedBall'.mp hy).trans_lt hab')
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hcover hv)
    obtain ⟨hzZ, hvz⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hzZ, mem_ball.mpr
      (by linarith [dist_triangle y v z, mem_ball.mp hvz])⟩⟩
  have hT : T = univ := (isClopen_iff.mp (show IsClopen T from ⟨hclosed,hopen⟩)).resolve_left
    (show T.Nonempty from ⟨0, hnonpos le_rfl⟩).ne_empty
  exact (hT.symm ▸ mem_univ r : r ∈ T)

end Metric
