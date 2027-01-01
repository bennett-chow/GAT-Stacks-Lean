/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Tactic.Linarith

/-! # Comparing marked distances using tests at finitely many regular points -/

open Filter

namespace Metric

variable {X Y I : Type*} [MetricSpace X] [MetricSpace Y]

/-- A test for a single ordered pair, with separate errors at the two ends. -/
theorem dist_le_of_marked_test (a b : X) (p q : Y) (r : ℝ) (u v : ℝ)
    (h : dist p q ≤ |u - v| + r) (f : X → ℝ)
    (ha : |u - f a| ≤ r) (hb : |v - f b| ≤ r)
    (hf : |f a - f b| ≤ dist a b) :
    dist p q ≤ dist a b + 3 * r := by
  rw [abs_le] at ha hb hf
  rcases le_total v u with huv | huv
  · rw [abs_of_nonneg (sub_nonneg.mpr huv)] at h
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr huv)] at h
    linarith

/-- The same index must approximate both a point and its actual image. -/
theorem abs_dist_sub_dist_of_common_net (π : X → Y) (a : I → X) (b : I → Y)
    (r e : ℝ) (cover : ∀ x, ∃ i, dist x (a i) ≤ r ∧ dist (π x) (b i) ≤ r)
    (pairs : ∀ i j, |dist (a i) (a j) - dist (b i) (b j)| ≤ e) (x y : X) :
    |dist x y - dist (π x) (π y)| ≤ e + 4 * r := by
  obtain ⟨i, hxi, hpi⟩ := cover x
  obtain ⟨j, hyj, hpj⟩ := cover y
  have h := abs_le.mp (pairs i j)
  rw [dist_comm y] at hyj
  rw [dist_comm (π y)] at hpj
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h₁ := dist_triangle4 (π x) (b i) (b j) (π y)
    have h₂ := dist_triangle4 (a i) x y (a j)
    rw [dist_comm (a i) x, dist_comm y (a j)] at h₂
    linarith
  · have h₁ := dist_triangle4 x (a i) (a j) y
    have h₂ := dist_triangle4 (b i) (π x) (π y) (b j)
    rw [dist_comm (b i) (π x), dist_comm (π y) (b j)] at h₂
    linarith

/-- A different starting time is permitted for each pair. The source space varies. -/
theorem eventually_distortion_of_common_net {T : Type*} {l : Filter T}
    {Z : T → Type*} [∀ t, MetricSpace (Z t)] [Finite I]
    (π : ∀ t, Z t → Y) (a : ∀ t, I → Z t) (b : I → Y) (r e : ℝ)
    (cover : ∀ᶠ t in l, ∀ x, ∃ i, dist x (a t i) ≤ r ∧ dist (π t x) (b i) ≤ r)
    (pairs : ∀ i j, ∀ᶠ t in l, |dist (a t i) (a t j) - dist (b i) (b j)| ≤ e) :
    ∀ᶠ t in l, ∀ x y, |dist x y - dist (π t x) (π t y)| ≤ e + 4 * r := by
  have allPairs : ∀ᶠ t in l, ∀ i j, |dist (a t i) (a t j) - dist (b i) (b j)| ≤ e :=
    eventually_all.mpr fun i => eventually_all.mpr (pairs i)
  filter_upwards [cover, allPairs] with t hc hp
  exact abs_dist_sub_dist_of_common_net (π t) (a t) b r e hc hp

/-- Surjectivity compares with the whole target. A common regular net can depend
on the accuracy and the starting time can depend on the pair of indices. -/
theorem tendsto_ghDist_of_common_nets {T : Type*} {l : Filter T}
    {Z : T → Type*} [∀ t, MetricSpace (Z t)] [∀ t, CompactSpace (Z t)]
    [∀ t, Nonempty (Z t)] [CompactSpace Y] [Nonempty Y]
    (π : ∀ t, Z t → Y) (onto : ∀ t, Function.Surjective (π t))
    (nets : ∀ r : ℝ, 0 < r → ∃ (n : ℕ) (a : ∀ t, Fin n → Z t) (b : Fin n → Y),
      (∀ᶠ t in l, ∀ x, ∃ i, dist x (a t i) ≤ r ∧ dist (π t x) (b i) ≤ r) ∧
      ∀ i j, ∀ᶠ t in l, |dist (a t i) (a t j) - dist (b i) (b j)| ≤ 3 * r) :
    Tendsto (fun t => GromovHausdorff.ghDist (Z t) Y) l (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, a, b, hc, hp⟩ := nets (ε / 4) (by linarith)
  filter_upwards [eventually_distortion_of_common_net π a b _ _ hc hp] with t h
  let f : ↥(Set.univ : Set (Z t)) → Y := fun x => π t x
  have hb := GromovHausdorff.ghDist_le_of_approx_subsets f
    (ε₁ := 0) (ε₂ := 3 * (ε / 4) + 4 * (ε / 4)) (ε₃ := 0)
    (fun x => ⟨x, Set.mem_univ x, by simp⟩)
    (by
      intro y
      obtain ⟨x, rfl⟩ := onto t y
      exact ⟨⟨x, Set.mem_univ x⟩, by simp [f]⟩)
    (fun x y => h x y)
  have h₀ : 0 ≤ GromovHausdorff.ghDist (Z t) Y := by
    obtain ⟨_, _, _, _, he⟩ := GromovHausdorff.ghDist_eq_hausdorffDist (Z t) Y
    rw [he]
    exact hausdorffDist_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h₀]
  linarith

end Metric
