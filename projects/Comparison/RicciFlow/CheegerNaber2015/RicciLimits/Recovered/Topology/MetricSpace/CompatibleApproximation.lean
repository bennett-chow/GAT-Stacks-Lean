/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.HausdorffGraph
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Instances.Real.Lemmas

/-! Explicit overlap errors for approximation maps through the original limiting graph. -/

noncomputable section
open Set Filter Metric TopologicalSpace
open scoped Topology
namespace Metric

theorem dist_compatible_approximations_le
    {X A B Z : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace A] [MetricSpace B] [MetricSpace Z]
    (e : X → A) (f : X → B) (he : Continuous e) (hf : Continuous f)
    (L : NonemptyCompacts A) (K : NonemptyCompacts B)
    (j : L → K) (hj : Continuous j)
    (k : L → Z) (l : K → Z) (hk : Isometry k) (hl : Isometry l)
    (hcomm : l ∘ j = k) (F : X → L) (G : X → K)
    {a b : ℝ} (ha : ∀ x, dist (e x) (F x : A) ≤ a)
    (hb : ∀ x, dist (f x) (G x : B) ≤ b) (x : X) :
    dist (k (F x)) (l (G x)) ≤ a + b + 2 *
      hausdorffDist (range fun y => (e y, f y))
        (range fun z : L => ((z : A), (j z : B))) := by
  let S : Set (A × B) := range fun y => (e y, f y)
  let T : Set (A × B) := range fun z : L => ((z : A), (j z : B))
  have hS : IsCompact S := isCompact_range (he.prodMk hf)
  have hT : IsCompact T :=
    isCompact_range (continuous_subtype_val.prodMk (continuous_subtype_val.comp hj))
  have hfin : hausdorffEDist S T ≠ ⊤ := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (range_nonempty _) (range_nonempty _) hS.isBounded hT.isBounded
  obtain ⟨y, ⟨z, rfl⟩, hz⟩ := hT.exists_infDist_eq_dist (range_nonempty _) (e x, f x)
  have hnear : dist (e x, f x) ((z : A), (j z : B)) ≤ hausdorffDist S T := by
    rw [← hz]
    exact infDist_le_hausdorffDist_of_mem (mem_range_self x) hfin
  rw [Prod.dist_eq] at hnear
  have h1 := (le_max_left (dist (e x) (z : A)) (dist (f x) (j z : B))).trans hnear
  have h2 := (le_max_right (dist (e x) (z : A)) (dist (f x) (j z : B))).trans hnear
  have htri := dist_triangle (k (F x)) (k z) (l (G x))
  rw [hk.dist_eq, ← congrFun hcomm z, Function.comp_apply, hl.dist_eq] at htri
  have hleft := dist_triangle (F x : A) (e x) (z : A)
  have hright := dist_triangle (j z : B) (f x) (G x : B)
  rw [dist_comm (F x : A) (e x)] at hleft
  rw [dist_comm (j z : B) (f x)] at hright
  change dist (k (F x)) (l (G x)) ≤ a + b + 2 * hausdorffDist S T
  have hx := ha x
  have hy := hb x
  change dist (k (F x)) (l (G x)) ≤ dist (F x : A) (z : A) +
    dist (j z : B) (G x : B) at htri
  linarith
theorem dist_nested_approximations_le
    {X Y : Type*} [PseudoMetricSpace Y]
    (S : ℕ → Set X) (hS : Monotone S) (F : ∀ m, S m → Y) (ε : ℕ → ℝ)
    (hstep : ∀ m x, dist (F m x)
      (F (m + 1) (Set.inclusion (hS (Nat.le_succ m)) x)) ≤ ε m)
    {m k : ℕ} (hmk : m ≤ k) (x : S m) :
    dist (F m x) (F k (Set.inclusion (hS hmk) x)) ≤ ∑ t ∈ Finset.Ico m k, ε t := by
  induction k, hmk using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    have h := dist_triangle (F m x) (F k (Set.inclusion (hS hmk) x))
      (F (k + 1) (Set.inclusion (hS (hmk.trans (Nat.le_succ k))) x))
    have hlast := hstep k (Set.inclusion (hS hmk) x)
    rw [Finset.sum_Ico_succ_top hmk]
    exact h.trans (add_le_add ih hlast)

theorem tendsto_sum_Ico_approximation_errors
    {ε : ℕ → ℕ → ℝ} (hε : ∀ m, Tendsto (ε m) atTop (𝓝 0)) (m k : ℕ) :
    Tendsto (fun n => ∑ t ∈ Finset.Ico m k, ε t n) atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.Ico m k)
    (fun t _ => hε t)
end Metric
