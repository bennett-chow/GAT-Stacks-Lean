/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted metric conclusions for either Chow–Lu theorem.
-/
import TwoSidedCheck
import PairCheck
import CenterUpper

/-! # One-sided and paired metric conclusions

The incoming estimates require no outgoing family. On the right the lower
estimate may depend on the local distance bound derived from common centers.
-/

open Filter Metric GromovHausdorff
open scoped Topology

namespace MMPCheck

section

variable {Y : Type*} [MetricSpace Y] [Nonempty Y] [CompactSpace Y]
    {Z : ℝ → Type*} [∀ t, MetricSpace (Z t)] [∀ t, CompactSpace (Z t)] [∀ t, Nonempty (Z t)]

/-- Every surjective marking has both estimates at that time. The limiting
assertions hold separately at any filter with marked convergence. -/
theorem one_side_estimates (π : ∀ t, Z t → Y) (onto : ∀ t, Function.Surjective (π t))
    (l : Filter ℝ) (marked : markedAt π l) :
    (∀ t, ghDist (Z t) Y ≤ graphError π t / 2 ∧
      (⨆ y, diam ((π t) ⁻¹' {y})) ≤ graphError π t) ∧
    Tendsto (graphError π) l (𝓝 0) ∧
    Tendsto (fun t => ghDist (Z t) Y) l (𝓝 0) ∧
    Tendsto (fun t => ⨆ y, diam ((π t) ⁻¹' {y})) l (𝓝 0) := by
  have bound (t : ℝ) (x y : Z t) :
      |dist x y - dist (π t x) (π t y)| ≤ graphError π t := by
    apply le_ciSup (f := fun p : Z t × Z t =>
      |dist p.1 p.2 - dist (π t p.1) (π t p.2)|) _ (x, y)
    refine ⟨diam (Set.univ : Set (Z t)) + diam (Set.univ : Set Y), ?_⟩
    rintro _ ⟨⟨u,v⟩,rfl⟩
    change |dist u v - dist (π t u) (π t v)| ≤ _
    have h₁ := dist_le_diam_of_mem (isCompact_univ.isBounded) (Set.mem_univ u) (Set.mem_univ v)
    have h₂ := dist_le_diam_of_mem (isCompact_univ.isBounded)
      (Set.mem_univ (π t u)) (Set.mem_univ (π t v))
    exact abs_le.mpr ⟨by linarith [dist_nonneg (x := u) (y := v)],
      by linarith [dist_nonneg (x := π t u) (y := π t v)]⟩
  have pos (t : ℝ) : 0 ≤ graphError π t := by
    obtain ⟨z⟩ := ‹∀ t, Nonempty (Z t)› t
    exact le_trans (abs_nonneg _) (bound t z z)
  have small : Tendsto (graphError π) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [marked (ε / 2) (half_pos hε)] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pos t)]
    exact lt_of_le_of_lt (ciSup_le fun p : Z t × Z t => (ht p.1 p.2).le) (half_lt_self hε)
  have fiber (t : ℝ) (y : Y) : diam ((π t) ⁻¹' {y}) ≤ graphError π t :=
    diam_fiber_le_of_dist_le_add (pos t)
      (fun x z => sub_le_iff_le_add'.mp (abs_le.mp (bound t x z)).2) y
  have graph (t : ℝ) : ghDist (Z t) Y ≤ graphError π t / 2 :=
    ghDist_le_of_surjective_distortion (onto t) (bound t)
  refine ⟨fun t => ⟨graph t, ciSup_le (fiber t)⟩, small, ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Eventually.of_forall graph, tendsto_nhds.mp small ε hε] with t h ht
    have hp : 0 ≤ ghDist (Z t) Y := by
      obtain ⟨_, _, _, _, he⟩ := ghDist_eq_hausdorffDist (Z t) Y
      rw [he]
      exact hausdorffDist_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pos t)] at ht
    linarith
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [tendsto_nhds.mp small ε hε] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pos t)] at ht
    have hp : 0 ≤ ⨆ y, diam ((π t) ⁻¹' {y}) := by
      obtain ⟨y⟩ := ‹Nonempty Y›
      exact diam_nonneg.trans (le_ciSup (f := fun y => diam ((π t) ⁻¹' {y}))
        (show BddAbove _ from ⟨graphError π t, Set.forall_mem_range.mpr (fiber t)⟩) y)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
    exact lt_of_le_of_lt (ciSup_le (fiber t)) ht

end

variable {Y : Type*} [MetricSpace Y] {Z : ℝ → Type*} [∀ t, MetricSpace (Z t)]

/-- The upper bound is used twice. It recovers the local control needed in the
lower argument, and compares the finitely many pairs of centers. -/
theorem marked_from_pairs {G : Type*} [TopologicalSpace G] (π : ∀ t, Z t → Y)
    (a : ∀ t, G → Z t) (b : G → Y) (l : Filter ℝ)
    (cb : Continuous b) (mark : ∀ᶠ t in l, ∀ x, π t (a t x) = b x)
    (cover : ∀ r : ℝ, 0 < r → ∃ (n : ℕ) (u : Fin n → G),
      ∀ᶠ t in l, ∀ z, ∃ i, dist z (a t (u i)) ≤ r ∧ dist (π t z) (b (u i)) ≤ r)
    (upper : ∀ x y, ∀ r : ℝ, 0 < r →
      ∀ᶠ t in l, dist (a t x) (a t y) ≤ dist (b x) (b y) + r)
    (lower : (∀ x, ∀ r : ℝ, 0 < r → ∃ U ∈ 𝓝 x, ∀ᶠ t in l, ∀ y ∈ U,
        dist (a t x) (a t y) ≤ r) →
      ∀ x y, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, dist (b x) (b y) < dist (a t x) (a t y) + ε) :
    markedAt π l := by
  have lo := lower (local_upper_from_centers π a b l cb mark cover upper)
  intro ε hε
  obtain ⟨n, u, hcover⟩ := cover (ε / 6) (by linarith)
  have pairs (i j : Fin n) :
      ∀ᶠ t in l, |dist (a t (u i)) (a t (u j)) - dist (b (u i)) (b (u j))| ≤ ε / 6 := by
    have hp : 0 < ε / 6 := by linarith
    filter_upwards [upper (u i) (u j) _ hp, lo (u i) (u j) _ hp] with t ht hl
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  filter_upwards [Metric.eventually_distortion_of_common_net π (fun t i => a t (u i))
    (b ∘ u) (ε / 6) (ε / 6) hcover pairs] with t ht
  exact fun z z' => (ht z z').trans_lt (by linarith)

end MMPCheck
