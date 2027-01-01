/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the marked completions in the two Chow–Lu theorems.
-/
import MarkedLimits
import OneSideEstimates

/-! # From fixed labels to the signed family

The lower estimate is allowed to use the local upper control derived
from common centers. All proper points use the original marking, including
the points outside the regular locus. The two proper domains need not agree.
-/

open Filter Metric GromovHausdorff
open scoped Topology

namespace MMPCheck

universe u

/-- The metric conclusions of the paired theorem, conditional on the incoming
marked convergence and the three outgoing inputs on the same regular labels. -/
theorem paired_conclusion {X : Type*} [MetricSpace X] [Nonempty X] [CompactSpace X]
    {G : Type*} [TopologicalSpace G] (A B : ℝ → Slice.{u} X)
    (ha : markedAt (fun t => (A t).map) (𝓝[<] 0))
    (a : ∀ t, G → (B t).space) (b : G → X) (cb : Continuous b)
    (mark : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, (B t).map (a t x) = b x)
    (cover : ∀ r : ℝ, 0 < r → ∃ (n : ℕ) (u : Fin n → G),
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z : (B t).space, ∃ i,
        dist z (a t (u i)) ≤ r ∧ dist ((B t).map z) (b (u i)) ≤ r)
    (upper : ∀ x y, ∀ r : ℝ, 0 < r →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (a t x) (a t y) ≤ dist (b x) (b y) + r)
    (lower : (∀ x, ∀ r : ℝ, 0 < r → ∃ U ∈ 𝓝 x, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∀ y ∈ U, dist (a t x) (a t y) ≤ r) →
      ∀ x y, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ),
        dist (b x) (b y) < dist (a t x) (a t y) + ε) :
    let C := splice A B
    let π := fun t => (C t).map
    let E := graphError π
    let H := fun t => ghDist (C t).space X
    let R := fun t => ⨆ y, diam ((π t) ⁻¹' {y})
    markedAt (fun t => (B t).map) (𝓝[>] 0) ∧ markedAt π (𝓝[≠] 0) ∧
    (∀ D, IsMarkedLimit A (𝓝[<] 0) D ↔ D = dist) ∧
    (∀ D, IsMarkedLimit B (𝓝[>] 0) D ↔ D = dist) ∧
    (∀ D, IsMarkedLimit C (𝓝[≠] 0) D ↔ D = dist) ∧
    Tendsto E (𝓝[≠] 0) (𝓝 0) ∧
    (∀ t, H t ≤ E t / 2 ∧ R t ≤ E t) ∧
    Tendsto H (𝓝[≠] 0) (𝓝 0) ∧ Tendsto R (𝓝[≠] 0) (𝓝 0) ∧
    ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) → (∀ᶠ n in atTop, τ n ≠ 0) →
      Tendsto (E ∘ τ) atTop (𝓝 0) ∧ Tendsto (H ∘ τ) atTop (𝓝 0) ∧
      Tendsto (R ∘ τ) atTop (𝓝 0) := by
  intro C π E H R
  have hb := marked_from_pairs (fun t => (B t).map) a b (𝓝[>] 0) cb mark cover upper lower
  obtain ⟨hl, hr⟩ := splice_marked A B ha hb
  have both : markedAt π (𝓝[≠] 0) := by
    intro ε hε
    rw [← nhdsLT_sup_nhdsGT, eventually_sup]
    exact ⟨hl ε hε, hr ε hε⟩
  obtain ⟨bounds, he, hh, hd⟩ := one_side_estimates π (fun t => (C t).onto) _ both
  refine ⟨hb, both, unique_marked_limit A _ ha, unique_marked_limit B _ hb,
    unique_marked_limit C _ both, he, bounds, hh, hd, ?_⟩
  intro τ hτ hn
  have ht : Tendsto τ atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨hτ, hn⟩
  exact ⟨he.comp ht, hh.comp ht, hd.comp ht⟩

end MMPCheck
