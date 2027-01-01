/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Tactic

/-! Transfer of compact Gromov--Hausdorff estimates under actual distance homotheties. -/
noncomputable section
open Set Metric GromovHausdorff
open scoped ENNReal
namespace Metric

private theorem compact_scaled_ranges_hausdorff_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    (F : X → V) (G : Y → V) (hF : Continuous F) (hG : Continuous G)
    {c : ℝ} (hc : 0 ≤ c) :
    hausdorffDist (range (fun x => c • F x)) (range (fun y => c • G y)) ≤
      c * hausdorffDist (range F) (range G) := by
  have hFc : IsCompact (range F) := isCompact_range hF
  have hGc : IsCompact (range G) := isCompact_range hG
  have hFn : (range F).Nonempty := range_nonempty F
  have hGn : (range G).Nonempty := range_nonempty G
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded hFn hGn hFc.isBounded hGc.isBounded
  apply hausdorffDist_le_of_mem_dist (mul_nonneg hc hausdorffDist_nonneg)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨z, ⟨y, rfl⟩, hmin⟩ := hGc.exists_infDist_eq_dist hGn (F x)
    refine ⟨c • G y, mem_range_self y, ?_⟩
    have hle := infDist_le_hausdorffDist_of_mem (mem_range_self x) hfin
    rw [hmin] at hle
    simpa only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
      using mul_le_mul_of_nonneg_left hle hc
  · rintro _ ⟨y, rfl⟩
    obtain ⟨z, ⟨x, rfl⟩, hmin⟩ := hFc.exists_infDist_eq_dist hFn (G y)
    refine ⟨c • F x, mem_range_self x, ?_⟩
    have hfin' : hausdorffEDist (range G) (range F) ≠ ⊤ := by
      rwa [hausdorffEDist_comm]
    have hle := infDist_le_hausdorffDist_of_mem (mem_range_self y) hfin'
    rw [hmin, hausdorffDist_comm] at hle
    simpa only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
      using mul_le_mul_of_nonneg_left hle hc

/-- Surjective maps that identify both compact metrics after a common positive
scaling transfer the actual Gromov--Hausdorff bound by that scaling. -/
theorem ghDist_le_mul_of_surjective_distance_scaling
    {X Y X' Y' : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [MetricSpace X'] [CompactSpace X'] [Nonempty X']
    [MetricSpace Y'] [CompactSpace Y'] [Nonempty Y']
    {c : ℝ} (hc : 0 < c) (f : X' → X) (g : Y' → Y)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hfd : ∀ x y, dist x y = c * dist (f x) (f y))
    (hgd : ∀ x y, dist x y = c * dist (g x) (g y)) :
    ghDist X' Y' ≤ c * ghDist X Y := by
  obtain ⟨F, G, hF, hG, hGH⟩ := ghDist_eq_hausdorffDist X Y
  let F' := fun x : X' => c • F (f x)
  let G' := fun y : Y' => c • G (g y)
  have hF' : Isometry F' := Isometry.of_dist_eq fun x y => by
    dsimp only [F']
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      ← dist_eq_norm, hF.dist_eq, ← hfd]
  have hG' : Isometry G' := Isometry.of_dist_eq fun x y => by
    dsimp only [G']
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      ← dist_eq_norm, hG.dist_eq, ← hgd]
  have hFr : range F' = range (fun x => c • F x) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨f x, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨x', rfl⟩ := hf x
      exact ⟨x', rfl⟩
  have hGr : range G' = range (fun y => c • G y) := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨g y, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨y', rfl⟩ := hg y
      exact ⟨y', rfl⟩
  calc
    ghDist X' Y' ≤ hausdorffDist (range F') (range G') := ghDist_le_hausdorffDist hF' hG'
    _ = hausdorffDist (range (fun x => c • F x)) (range (fun y => c • G y)) := by rw [hFr, hGr]
    _ ≤ c * hausdorffDist (range F) (range G) :=
      compact_scaled_ranges_hausdorff_le F G hF.continuous hG.continuous hc.le
    _ = c * ghDist X Y := by rw [hGH]
end Metric

/-! Exact closed-ball transport under surjective distance homotheties. -/
noncomputable section
open Set Metric GromovHausdorff
namespace Metric

private def homothetyClosedBallMap
    {X X' : Type*} [MetricSpace X] [MetricSpace X']
    {c : ℝ} (hc : 0 < c) (f : X' → X)
    (hfd : ∀ x y, dist x y = c * dist (f x) (f y)) (o : X') :
    closedBall o c → closedBall (f o) 1 := fun x => ⟨f x, by
      have hx : dist (x : X') o ≤ c := x.property
      rw [hfd] at hx
      change dist (f x) (f o) ≤ 1
      nlinarith⟩

private theorem homothetyClosedBallMap_surjective
    {X X' : Type*} [MetricSpace X] [MetricSpace X']
    {c : ℝ} (hc : 0 < c) (f : X' → X) (hf : Function.Surjective f)
    (hfd : ∀ x y, dist x y = c * dist (f x) (f y)) (o : X') :
    Function.Surjective (homothetyClosedBallMap hc f hfd o) := by
  intro y
  obtain ⟨x, hx⟩ := hf y
  have hmem : x ∈ closedBall o c := by
    change dist x o ≤ c
    rw [hfd, hx]
    have hy : dist (y : X) (f o) ≤ 1 := y.property
    nlinarith
  exact ⟨⟨x, hmem⟩, Subtype.ext hx⟩

/-- A common distance homothety transfers Gromov--Hausdorff control of exact
closed unit balls to exact closed balls at the scaled radius. -/
theorem ghDist_closedBall_le_mul_of_surjective_distance_scaling
    {X Y X' Y' : Type*}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    [MetricSpace X'] [ProperSpace X'] [MetricSpace Y'] [ProperSpace Y']
    {c : ℝ} (hc : 0 < c) (f : X' → X) (g : Y' → Y)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hfd : ∀ x y, dist x y = c * dist (f x) (f y))
    (hgd : ∀ x y, dist x y = c * dist (g x) (g y)) (o : X') (p : Y') :
    letI : Nonempty (closedBall o c) := ⟨⟨o, mem_closedBall_self hc.le⟩⟩
    letI : Nonempty (closedBall p c) := ⟨⟨p, mem_closedBall_self hc.le⟩⟩
    letI : Nonempty (closedBall (f o) (1 : ℝ)) :=
      ⟨⟨f o, mem_closedBall_self (by norm_num)⟩⟩
    letI : Nonempty (closedBall (g p) (1 : ℝ)) :=
      ⟨⟨g p, mem_closedBall_self (by norm_num)⟩⟩
    ghDist (closedBall o c) (closedBall p c) ≤
      c * ghDist (closedBall (f o) (1 : ℝ)) (closedBall (g p) (1 : ℝ)) := by
  let : Nonempty (closedBall o c) := ⟨⟨o, mem_closedBall_self hc.le⟩⟩
  let : Nonempty (closedBall p c) := ⟨⟨p, mem_closedBall_self hc.le⟩⟩
  let : Nonempty (closedBall (f o) (1 : ℝ)) :=
    ⟨⟨f o, mem_closedBall_self (by norm_num)⟩⟩
  let : Nonempty (closedBall (g p) (1 : ℝ)) :=
    ⟨⟨g p, mem_closedBall_self (by norm_num)⟩⟩
  apply ghDist_le_mul_of_surjective_distance_scaling hc
    (homothetyClosedBallMap hc f hfd o) (homothetyClosedBallMap hc g hgd p)
    (homothetyClosedBallMap_surjective hc f hf hfd o)
    (homothetyClosedBallMap_surjective hc g hg hgd p)
  · intro x y
    exact hfd x y
  · intro x y
    exact hgd x y
end Metric
