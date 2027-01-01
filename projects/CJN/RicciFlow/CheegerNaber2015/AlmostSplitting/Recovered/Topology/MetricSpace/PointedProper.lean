/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.Pointed
import Mathlib.Topology.MetricSpace.Isometry

/-! Complete pointed limits of proper spaces are proper.
Source: BBI Exercise 8.1.8, p.274. -/

noncomputable section
open Set Metric Filter
namespace Metric

/-- A complete pointed limit of proper spaces is proper. -/
theorem TendstoPointedGromovHausdorff.properSpace
    {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] [∀ n, ProperSpace (X n)]
    {o : ∀ n, X n} {Y : Type*} [PseudoMetricSpace Y] [CompleteSpace Y] {p : Y}
    (h : TendstoPointedGromovHausdorff X o p) : ProperSpace Y := by
  classical
  apply ProperSpace.of_isCompact_closedBall_of_le 0
  intro y r hr
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closedBall
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  let η := min (ε / 4) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηε : η ≤ ε / 4 := min_le_left _ _
  have hη1 : η ≤ 1 / 4 := min_le_right _ _
  let R := r + dist y p + 1
  have hR : 0 < R := by dsimp [R]; have := dist_nonneg (x := y) (y := p); linarith
  obtain ⟨n, f, _, hdist, hdense⟩ := (h R hR η hη).exists
  have htb : TotallyBounded (ball (o n) R) :=
    (isCompact_closedBall (o n) R).totallyBounded.subset ball_subset_closedBall
  obtain ⟨s, hs, hsfin, hcover⟩ := Metric.finite_approx_of_totallyBounded htb (ε / 4)
    (by positivity)
  let g : X n → Y := fun x => if hx : x ∈ ball (o n) R then f ⟨x, hx⟩ else p
  refine ⟨g '' s, hsfin.image g, ?_⟩
  intro z hz
  have hz' : dist z y ≤ r := hz
  have hzp : z ∈ ball p (R - η) := by
    change dist z p < R - η
    have ht := dist_triangle z y p
    dsimp [R]
    linarith
  obtain ⟨a, ha⟩ := hdense z hzp
  obtain ⟨b, hb, hab⟩ := mem_iUnion₂.mp (hcover a.property)
  have hbR := hs hb
  have hd := (abs_le.mp (hdist a ⟨b, hbR⟩)).2
  have ht := dist_triangle z (f a) (f ⟨b, hbR⟩)
  rw [dist_comm z (f a)] at ht
  change dist (f a) (f ⟨b, hbR⟩) - dist (a : X n) b ≤ η at hd
  have hab' : dist (a : X n) b < ε / 4 := hab
  apply mem_iUnion₂.mpr
  refine ⟨g b, mem_image_of_mem g hb, ?_⟩
  change dist z (g b) < ε
  simp only [g, dite_eq_left hbR]
  linarith
end Metric
