/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Topology.MetricSpace.MarkedNet
import RicciFlow.Analysis.Convex.TentTrace
import Mathlib.Analysis.Real.Sqrt

/-! # From approximately sharp distance tests to marked convergence -/

open Filter
open scoped Topology

namespace Metric

variable {T X Y : Type*} {p : Filter T} {Z : T → Type*}
    [∀ t, MetricSpace (Z t)] [MetricSpace Y]

/-- The test can depend on the ordered pair and the tolerance. The additive
loss and the excess of its squared Lipschitz constant both tend to zero. -/
theorem tendsto_dist_of_uniform_tests (a : ∀ t, X → Z t) (b : X → Y) (x y : X)
    (upper : ∀ r : ℝ, 0 < r → ∀ᶠ t in p, dist (a t x) (a t y) ≤ dist (b x) (b y) + r)
    (tests : ∀ η : ℝ, 0 < η → ∃ (H : X → ℝ) (w : T → X → ℝ),
      dist (b x) (b y) ≤ H x - H y + η ∧ TendstoUniformly w H p ∧
      ∀ᶠ t in p, w t x - w t y ≤ √(1 + η) * dist (a t x) (a t y)) :
    Tendsto (fun t => dist (a t x) (a t y)) p (𝓝 (dist (b x) (b y))) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    have gap : ∀ᶠ η : ℝ in 𝓝[>] 0, √(1 + η) * c + 3 * η < dist (b x) (b y) := by
      have lim : Tendsto (fun η : ℝ => √(1 + η) * c + 3 * η) (𝓝[>] 0) (𝓝 c) := by
        simpa [ContinuousWithinAt] using
          (show Continuous (fun η : ℝ => √(1 + η) * c + 3 * η) by
            fun_prop).continuousWithinAt (s := Set.Ioi 0) (x := 0)
      exact lim.eventually (gt_mem_nhds hc)
    have pos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
    obtain ⟨η, hη, hgap⟩ := (pos.and gap).exists
    obtain ⟨H, w, hH, hw, lip⟩ := tests η hη
    filter_upwards [tendstoUniformly_iff.mp hw η hη, lip] with t ht hLip
    have hx := ht x
    have hy := ht y
    rw [Real.dist_eq, abs_lt] at hx hy
    by_contra! h
    have hd := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (1 + η))
    linarith
  · intro c hc
    filter_upwards [upper ((c - dist (b x) (b y)) / 2) (by linarith)] with t ht
    linarith

/-- Simultaneous distortion and Gromov–Hausdorff limits. Only the regular
labels carry the comparison tests. The cover uses the same centers in both
spaces, but can depend on the accuracy. -/
theorem marked_and_gh_of_uniform_tests [∀ t, CompactSpace (Z t)] [∀ t, Nonempty (Z t)]
    [CompactSpace Y] [Nonempty Y] (π : ∀ t, Z t → Y) (onto : ∀ t, Function.Surjective (π t))
    (a : ∀ t, X → Z t) (b : X → Y)
    (cover : ∀ r : ℝ, 0 < r → ∃ (n : ℕ) (s : Fin n → X),
      ∀ᶠ t in p, ∀ z, ∃ i, dist z (a t (s i)) ≤ r ∧ dist (π t z) (b (s i)) ≤ r)
    (upper : ∀ x y, ∀ r : ℝ, 0 < r →
      ∀ᶠ t in p, dist (a t x) (a t y) ≤ dist (b x) (b y) + r)
    (tests : ∀ x y, ∀ η : ℝ, 0 < η → ∃ (H : X → ℝ) (w : T → X → ℝ),
      dist (b x) (b y) ≤ H x - H y + η ∧ TendstoUniformly w H p ∧
      ∀ᶠ t in p, w t x - w t y ≤ √(1 + η) * dist (a t x) (a t y)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in p, ∀ z z',
      |dist z z' - dist (π t z) (π t z')| < ε) ∧
    Tendsto (fun t => GromovHausdorff.ghDist (Z t) Y) p (𝓝 0) := by
  have pair (x y : X) (r : ℝ) (hr : 0 < r) :
      ∀ᶠ t in p, |dist (a t x) (a t y) - dist (b x) (b y)| ≤ r := by
    have h := tendsto_dist_of_uniform_tests a b x y (upper x y) (tests x y)
    filter_upwards [tendsto_nhds.mp h r hr] with t ht
    exact (Real.dist_eq _ _ ▸ ht : |dist (a t x) (a t y) - dist (b x) (b y)| < r).le
  constructor
  · intro ε hε
    obtain ⟨n, s, hc⟩ := cover (ε / 6) (by linarith)
    have h := eventually_distortion_of_common_net π (fun t i => a t (s i)) (b ∘ s)
      (ε / 6) (ε / 6) hc (fun i j => pair (s i) (s j) _ (by linarith))
    filter_upwards [h] with t ht
    exact fun z z' => (ht z z').trans_lt (by linarith)
  · apply tendsto_ghDist_of_common_nets π onto
    intro r hr
    obtain ⟨n, s, hc⟩ := cover r hr
    exact ⟨n, fun t i => a t (s i), b ∘ s, hc, fun i j =>
      pair (s i) (s j) _ (by linarith)⟩

end Metric

open MeasureTheory Set

namespace Metric

/-- Marked convergence through a restart from convex parameter slices and
weak limits. The Lipschitz estimate for the representatives, the upper
distance comparison and existence of common nets are geometric inputs. -/
theorem marked_and_gh_of_weak_tents {T X Y : Type*} {p : Filter T} {Z : T → Type*}
    [∀ t, MetricSpace (Z t)] [∀ t, CompactSpace (Z t)] [∀ t, Nonempty (Z t)]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (π : ∀ t, Z t → Y) (onto : ∀ t, Function.Surjective (π t))
    (a : ∀ t, X → Z t) (b : X → Y)
    (cover : ∀ r : ℝ, 0 < r → ∃ (n : ℕ) (s : Fin n → X),
      ∀ᶠ t in p, ∀ z, ∃ i, dist z (a t (s i)) ≤ r ∧ dist (π t z) (b (s i)) ≤ r)
    (upper : ∀ x y, ∀ r : ℝ, 0 < r →
      ∀ᶠ t in p, dist (a t x) (a t y) ≤ dist (b x) (b y) + r)
    (tests : ∀ x y, ∀ η : ℝ, 0 < η →
      ∃ (R : ℝ) (H : X → ℝ) (ψ : X → ℝ → ℝ) (w : T → X → ℝ)
        (e : T → ℝ) (d : T → ℕ → ℝ) (u : T → ℕ → X → ℝ → ℝ),
        0 < R ∧ Continuous H ∧ Integrable H μ ∧ dist (b x) (b y) ≤ H x - H y + η ∧
        (∀ z, ConvexOn ℝ (Icc (-R) R) (ψ z) ∧ ∀ r ∈ Icc (-R) R,
          ψ z r ≤ ψ z 0 + r * H z + (1 + η) * r ^ 2 / 4) ∧
        Tendsto e p (𝓝 0) ∧
        (∀ᶠ t in p, w t x - w t y ≤ √(1 + η) * dist (a t x) (a t y)) ∧
        ∀ᶠ t in p, Continuous (w t) ∧ Integrable (w t) μ ∧
          Tendsto (d t) atTop (𝓝 0) ∧ (∀ᶠ i in atTop, 0 < d t i) ∧
          (∀ᶠ i in atTop, ∀ z, ConvexOn ℝ (Icc (-R) R) (u t i z) ∧
            ContinuousOn (u t i z) (Icc (-R) R) ∧
            ∀ r ∈ Icc (-R) R, |u t i z r - ψ z r| ≤ e t) ∧
          (∀ᶠ i in atTop, Integrable (fun z => Real.tentSlope (u t i z) (d t i)) μ) ∧
          ∀ s, MeasurableSet s →
            Tendsto (fun i => ∫ z in s, Real.tentSlope (u t i z) (d t i) ∂μ) atTop
              (𝓝 (∫ z in s, w t z ∂μ))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in p, ∀ z z',
      |dist z z' - dist (π t z) (π t z')| < ε) ∧
    Tendsto (fun t => GromovHausdorff.ghDist (Z t) Y) p (𝓝 0) := by
  refine marked_and_gh_of_uniform_tests π onto a b cover upper ?_
  intro x y η hη
  obtain ⟨R, H, ψ, w, e, d, u, hR, hH, iH, detects, terminal, he, lip, data⟩ := tests x y η hη
  have trace := Real.tendstoUniformly_of_weak_tentSlope (by positivity : 0 ≤ 1 + η)
    hR hH iH terminal he data
  exact ⟨H, w, detects, trace, lip⟩

end Metric
