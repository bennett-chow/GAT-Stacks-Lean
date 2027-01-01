/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-! Based compact-ball approximation maps transported through distance homotheties. -/
noncomputable section
open Set Metric
namespace Metric

/-- Transport the actual based map, its distortion and image coverage under
surjective distance scalings. No compactness or geodesic structure is required. -/
theorem exists_closedBall_approximation_of_surjective_distance_scaling
    {X Y X' Y' : Type*}
    [MetricSpace X] [MetricSpace Y] [MetricSpace X'] [MetricSpace Y']
    {c ε : ℝ} (hc : 0 < c) (f : X' → X) (g : Y' → Y)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hfd : ∀ x y, dist x y = c * dist (f x) (f y))
    (hgd : ∀ x y, dist x y = c * dist (g x) (g y)) (o : X') (p : Y')
    (F : closedBall (f o) (1 : ℝ) → closedBall (g p) (1 : ℝ))
    (hF0 : F ⟨f o, mem_closedBall_self (by norm_num)⟩ =
      ⟨g p, mem_closedBall_self (by norm_num)⟩)
    (hFd : ∀ x y, |dist (F x) (F y) - dist x y| ≤ ε)
    (hFden : ∀ y, ∃ x, dist (F x) y ≤ ε) :
    ∃ F' : closedBall o c → closedBall p c,
      F' ⟨o, mem_closedBall_self hc.le⟩ = ⟨p, mem_closedBall_self hc.le⟩ ∧
      (∀ x y, |dist (F' x) (F' y) - dist x y| ≤ c * ε) ∧
      ∀ y, ∃ x, dist (F' x) y ≤ c * ε := by
  classical
  let ff : closedBall o c → closedBall (f o) (1 : ℝ) := fun x => ⟨f x, by
    have hx : dist (x : X') o ≤ c := x.property
    rw [hfd] at hx
    change dist (f x) (f o) ≤ 1
    nlinarith⟩
  let gg : closedBall p c → closedBall (g p) (1 : ℝ) := fun y => ⟨g y, by
    have hy : dist (y : Y') p ≤ c := y.property
    rw [hgd] at hy
    change dist (g y) (g p) ≤ 1
    nlinarith⟩
  have hffs : Function.Surjective ff := by
    intro x
    obtain ⟨a, ha⟩ := hf x
    have hmem : a ∈ closedBall o c := by
      change dist a o ≤ c
      rw [hfd, ha]
      have hx : dist (x : X) (f o) ≤ 1 := x.property
      nlinarith
    exact ⟨⟨a, hmem⟩, Subtype.ext ha⟩
  have hggs : Function.Surjective gg := by
    intro y
    obtain ⟨a, ha⟩ := hg y
    have hmem : a ∈ closedBall p c := by
      change dist a p ≤ c
      rw [hgd, ha]
      have hy : dist (y : Y) (g p) ≤ 1 := y.property
      nlinarith
    exact ⟨⟨a, hmem⟩, Subtype.ext ha⟩
  have hggi : Function.Injective gg := by
    intro x y hxy
    apply Subtype.ext
    apply dist_eq_zero.mp
    rw [hgd, show g (x : Y') = g (y : Y') from congrArg Subtype.val hxy,
      dist_self, mul_zero]
  choose inv hinv using hggs
  let F' : closedBall o c → closedBall p c := fun x => inv (F (ff x))
  have hFgg (x : closedBall o c) : gg (F' x) = F (ff x) := hinv _
  have hdff (x y : closedBall o c) : dist x y = c * dist (ff x) (ff y) := hfd x y
  have hdgg (x y : closedBall p c) : dist x y = c * dist (gg x) (gg y) := hgd x y
  refine ⟨F', ?_, ?_, ?_⟩
  · apply hggi
    rw [hFgg]
    exact hF0
  · intro x y
    rw [hdgg, hFgg, hFgg, hdff, ← mul_sub, abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (hFd (ff x) (ff y)) hc.le
  · intro y
    obtain ⟨x, hx⟩ := hFden (gg y)
    obtain ⟨x', hx'⟩ := hffs x
    refine ⟨x', ?_⟩
    rw [hdgg, hFgg, hx']
    exact mul_le_mul_of_nonneg_left hx hc.le
end Metric
