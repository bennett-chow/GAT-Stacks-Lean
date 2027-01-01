/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted check of the comparison in the Chow–Lu restart proof.
-/
import RicciFlow.Topology.MetricSpace.TentRestart
import TwoSidedCheck

open Filter Metric
open scoped Topology

namespace MMPCheck

/-- The proper source s, the dual maximizer and the time threshold can all
depend on the two labels and the tolerance. The witness v is a single
difference of outgoing values. No joint choice of functions in time occurs. -/
theorem pair_check {G Y : Type*} [MetricSpace Y] {Z : ℝ → Type*}
    [∀ t, MetricSpace (Z t)] (π : ∀ t, Z t → Y) (a : ∀ t, G → Z t) (b : G → Y)
    (l : Filter ℝ) (I : Set ℝ) (A : ℝ → Type*) (F : ∀ s, A s → G → ℝ)
    (gap : ℝ → G → G → ℝ)
    (recover : ∀ x y, IsLUB ((fun s => gap s x y) '' I) (dist (b x) (b y)))
    (attain : ∀ s ∈ I, ∀ x y, IsGreatest
      {r : ℝ | ∃ f : A s, |F s f x - F s f y| = r} (gap s x y))
    (cover : ∀ r : ℝ, 0 < r → ∃ (n : ℕ) (u : Fin n → G),
      ∀ᶠ t in l, ∀ z, ∃ i, dist z (a t (u i)) ≤ r ∧ dist (π t z) (b (u i)) ≤ r)
    (upper : ∀ x y, ∀ r : ℝ, 0 < r →
      ∀ᶠ t in l, dist (a t x) (a t y) ≤ dist (b x) (b y) + r)
    (transfer : ∀ x y, ∀ s ∈ I, ∀ f : A s, |F s f x - F s f y| = gap s x y →
      ∀ η : ℝ, 0 < η → ∀ᶠ t in l, ∃ v : ℝ,
        |F s f x - F s f y| ≤ v + η ∧ v ≤ √(1 + η) * dist (a t x) (a t y)) :
    markedAt π l := by
  have limit (x y : G) :
      Tendsto (fun t => dist (a t x) (a t y)) l (𝓝 (dist (b x) (b y))) := by
    apply tendsto_order.mpr
    constructor
    · intro c hc
      have lim : Tendsto (fun η : ℝ => √(1 + η) * c + 2 * η) (𝓝[>] 0) (𝓝 c) := by
        simpa [ContinuousWithinAt] using
          (show Continuous (fun η : ℝ => √(1 + η) * c + 2 * η) by
            fun_prop).continuousWithinAt (s := Set.Ioi 0) (x := 0)
      have pos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
      obtain ⟨η, hη, hgap⟩ := (pos.and (lim.eventually (gt_mem_nhds hc))).exists
      have pick : ∃ s ∈ I, dist (b x) (b y) - η < gap s x y := by
        by_contra! h
        have bound : dist (b x) (b y) ≤ dist (b x) (b y) - η := by
          apply (recover x y).2
          rintro _ ⟨s, hs, rfl⟩
          exact h s hs
        linarith
      obtain ⟨s, hs, hnear⟩ := pick
      obtain ⟨f, hf⟩ := (attain s hs x y).1
      filter_upwards [transfer x y s hs f hf η hη] with t ht
      obtain ⟨v, hv, hd⟩ := ht
      by_contra! h
      have := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (1 + η))
      linarith
    · intro c hc
      filter_upwards [upper x y ((c - dist (b x) (b y)) / 2) (by linarith)] with t ht
      linarith
  intro ε hε
  obtain ⟨n, u, hcover⟩ := cover (ε / 6) (by linarith)
  have pairs (i j : Fin n) :
      ∀ᶠ t in l, |dist (a t (u i)) (a t (u j)) - dist (b (u i)) (b (u j))| ≤ ε / 6 := by
    filter_upwards [Metric.tendsto_nhds.mp (limit (u i) (u j)) (ε / 6) (by linarith)] with t ht
    rw [Real.dist_eq] at ht
    exact ht.le
  filter_upwards [Metric.eventually_distortion_of_common_net π (fun t i => a t (u i))
    (b ∘ u) (ε / 6) (ε / 6) hcover pairs] with t ht
  exact fun z z' => (ht z z').trans_lt (by linarith)

end MMPCheck
