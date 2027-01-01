/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison for the two Chow–Lu distance limits.
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-! # Local oscillation from the common centers

The pointwise upper distance estimate and a simultaneous net already imply
the upper bound near each fixed label needed by the weak-slope comparison.
There is no extra convergence assumption on the moving metrics.
-/

open Filter Metric
open scoped Topology

namespace MMPCheck

/-- One center covers the moving label y in both metrics. Only the finitely
many upper inequalities with first endpoint x must hold simultaneously. -/
theorem local_upper_from_centers {G Y : Type*} [TopologicalSpace G] [MetricSpace Y]
    {Z : ℝ → Type*} [∀ t, MetricSpace (Z t)]
    (π : ∀ t, Z t → Y) (a : ∀ t, G → Z t) (b : G → Y) (l : Filter ℝ)
    (cb : Continuous b) (mark : ∀ᶠ t in l, ∀ x, π t (a t x) = b x)
    (cover : ∀ r : ℝ, 0 < r → ∃ (n : ℕ) (u : Fin n → G),
      ∀ᶠ t in l, ∀ z, ∃ i, dist z (a t (u i)) ≤ r ∧ dist (π t z) (b (u i)) ≤ r)
    (upper : ∀ x y, ∀ r : ℝ, 0 < r →
      ∀ᶠ t in l, dist (a t x) (a t y) ≤ dist (b x) (b y) + r) :
    ∀ x, ∀ r : ℝ, 0 < r → ∃ U ∈ 𝓝 x, ∀ᶠ t in l, ∀ y ∈ U, dist (a t x) (a t y) ≤ r := by
  intro x r hr
  have h : 0 < r / 4 := by linarith
  obtain ⟨n, u, hc⟩ := cover _ h
  have good : ∀ᶠ t in l, ∀ i, dist (a t x) (a t (u i)) ≤ dist (b x) (b (u i)) + r / 4 :=
    eventually_all.mpr fun i => upper x (u i) _ h
  refine ⟨b ⁻¹' ball (b x) (r / 4), cb.continuousAt.preimage_mem_nhds (ball_mem_nhds _ h), ?_⟩
  filter_upwards [good, hc, mark] with t ht net marked
  intro y hy
  have near : dist (b x) (b y) < r / 4 := by rw [dist_comm]; exact hy
  obtain ⟨i, hi, hj⟩ := net (a t y)
  rw [marked] at hj
  rw [dist_comm] at hi
  linarith only [dist_triangle (a t x) (a t (u i)) (a t y),
    dist_triangle (b x) (b y) (b (u i)), ht i, hi, hj, near]

end MMPCheck
