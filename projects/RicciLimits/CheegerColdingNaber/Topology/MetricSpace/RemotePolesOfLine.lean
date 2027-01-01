/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.Pointed
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic

/-! Actual remote poles with arbitrarily small excess from a line in a pointed limit. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace Metric

/-- A based isometric real line in a pointed limit supplies arbitrarily remote
source poles with small actual triangle excess. No source splitting or geodesic
structure is assumed. -/
theorem TendstoPointedGromovHausdorff.exists_remote_poles_of_line
    {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y : Type*} [MetricSpace Y] {p : Y}
    (hlim : TendstoPointedGromovHausdorff X o p)
    (γ : ℝ → Y) (hγ : Isometry γ) (hγ0 : γ 0 = p)
    {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ a b : X n,
      L ≤ dist (o n) a ∧ L ≤ dist (o n) b ∧
        dist a (o n) + dist b (o n) - dist a b ≤ ε := by
  let T := L + 1
  let S := 2 * T + 1
  let η := min (ε / 8) (1 / 8)
  have hT : 0 < T := by dsimp only [T]; linarith
  have hS : 0 < S := by dsimp only [S]; positivity
  have hη : 0 < η := lt_min (div_pos hε (by norm_num)) (by norm_num)
  have hηε : η ≤ ε / 8 := min_le_left _ _
  have hη1 : η ≤ 1 / 8 := min_le_right _ _
  have hminus : dist (γ (-T)) p = T := by
    rw [← hγ0, hγ.dist_eq, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hT]
  have hplus : dist (γ T) p = T := by
    rw [← hγ0, hγ.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hT]
  have hsep : dist (γ (-T)) (γ T) = 2 * T := by
    rw [hγ.dist_eq, Real.dist_eq, show -T - T = -(2 * T) by ring,
      abs_neg, abs_of_pos (mul_pos (by norm_num) hT)]
  filter_upwards [hlim S hS η hη] with n hn
  obtain ⟨f, hf0, hfd, hden⟩ := hn
  let oo : ball (o n) S := ⟨o n, by simp only [mem_ball, dist_self]; exact hS⟩
  have hf00 : f oo = p := hf0
  have hmemMinus : γ (-T) ∈ ball p (S - η) := by
    change dist (γ (-T)) p < S - η
    rw [hminus]
    dsimp only [S]
    linarith
  have hmemPlus : γ T ∈ ball p (S - η) := by
    change dist (γ T) p < S - η
    rw [hplus]
    dsimp only [S]
    linarith
  obtain ⟨a, ha⟩ := hden (γ (-T)) hmemMinus
  obtain ⟨b, hb⟩ := hden (γ T) hmemPlus
  have hda := abs_le.mp (hfd a oo)
  have hdb := abs_le.mp (hfd b oo)
  change -η ≤ dist (f a) (f oo) - dist (a : X n) (o n) ∧
    dist (f a) (f oo) - dist (a : X n) (o n) ≤ η at hda
  change -η ≤ dist (f b) (f oo) - dist (b : X n) (o n) ∧
    dist (f b) (f oo) - dist (b : X n) (o n) ≤ η at hdb
  rw [hf00] at hda hdb
  have ha1 := dist_triangle (f a) (γ (-T)) p
  have ha2 := dist_triangle (γ (-T)) (f a) p
  rw [hminus] at ha1 ha2
  rw [dist_comm (γ (-T)) (f a)] at ha2
  have hb1 := dist_triangle (f b) (γ T) p
  have hb2 := dist_triangle (γ T) (f b) p
  rw [hplus] at hb1 hb2
  rw [dist_comm (γ T) (f b)] at hb2
  have hpairs := (abs_le.mp (hfd a b)).2
  change dist (f a) (f b) - dist (a : X n) (b : X n) ≤ η at hpairs
  have ht := dist_triangle4 (γ (-T)) (f a) (f b) (γ T)
  rw [hsep, dist_comm (γ (-T)) (f a)] at ht
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [dist_comm]
    dsimp only [T] at ha2
    linarith [hda.2]
  · rw [dist_comm]
    dsimp only [T] at hb2
    linarith [hdb.2]
  · linarith [hda.1, hdb.1]
end Metric
