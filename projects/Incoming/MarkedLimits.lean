/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted marked limit and sequence check for Chow–Lu.
-/
import IncomingFamily

open Filter Set Metric GromovHausdorff
open scoped Topology

namespace MMPCheck

universe u
variable {X : Type*} [MetricSpace X]

/-- A distance candidate is tested on the actual graph, at all proper points. -/
def IsMarkedLimit (B : ℝ → Slice.{u} X) (l : Filter ℝ) (D : X → X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, ∀ x y : (B t).space,
    |dist x y - D ((B t).map x) ((B t).map y)| < ε

/-- Surjectivity allows the same pair of lifts to test two candidate limits.
The competitor need not be assumed continuous. -/
theorem unique_marked_limit (B : ℝ → Slice.{u} X) (l : Filter ℝ) [l.NeBot]
    (h : markedAt (fun t => (B t).map) l) (D : X → X → ℝ) :
    IsMarkedLimit B l D ↔ D = dist := by
  constructor
  · intro hD
    funext x y
    by_contra hne
    let ε := |D x y - dist x y|
    have he : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨t, h₁, h₂⟩ := ((h (ε / 2) (half_pos he)).and (hD (ε / 2) (half_pos he))).exists
    obtain ⟨a, ha⟩ := (B t).onto x
    obtain ⟨b, hb⟩ := (B t).onto y
    have hx := h₁ a b
    have hy := h₂ a b
    change |dist a b - dist ((B t).map a) ((B t).map b)| < ε / 2 at hx
    rw [ha, hb] at hx hy
    have htri := abs_sub_le (D x y) (dist a b) (dist x y)
    rw [abs_sub_comm (D x y) (dist a b)] at htri
    exact (lt_irrefl ε) (htri.trans_lt ((add_lt_add hy hx).trans_eq (add_halves ε)))
  rintro rfl
  exact h

/-- The time parameter is allowed to cross the event infinitely often.
At every step the two model-specific markings are kept unchanged. -/
theorem alternating_times [Nonempty X] [CompactSpace X] (A B : ℝ → Slice.{u} X)
    (ha : markedAt (fun t => (A t).map) (𝓝[<] 0))
    (hb : markedAt (fun t => (B t).map) (𝓝[>] 0)) :
    let C := splice A B
    let π := fun t => (C t).map
    let E := graphError π
    let H := fun t => ghDist (C t).space X
    let R := fun t => ⨆ y, diam ((π t) ⁻¹' {y})
    (∀ D, IsMarkedLimit A (𝓝[<] 0) D ↔ D = dist) ∧
    (∀ D, IsMarkedLimit B (𝓝[>] 0) D ↔ D = dist) ∧
    (∀ D, IsMarkedLimit C (𝓝[≠] 0) D ↔ D = dist) ∧
    Tendsto E (𝓝[≠] 0) (𝓝 0) ∧
    (∀ᶠ t in 𝓝[≠] (0 : ℝ), H t ≤ E t / 2 ∧ R t ≤ E t) ∧
    Tendsto H (𝓝[≠] 0) (𝓝 0) ∧ Tendsto R (𝓝[≠] 0) (𝓝 0) ∧
    ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) → (∀ᶠ n in atTop, τ n ≠ 0) →
      Tendsto (E ∘ τ) atTop (𝓝 0) ∧ Tendsto (H ∘ τ) atTop (𝓝 0) ∧
      Tendsto (R ∘ τ) atTop (𝓝 0) := by
  intro C π E H R
  obtain ⟨hl, hr⟩ := splice_marked A B ha hb
  obtain ⟨hm, he, hg, hh, hd⟩ := two_sided_check π
    (Eventually.of_forall fun t => (C t).onto) hl hr
  refine ⟨unique_marked_limit A _ ha, unique_marked_limit B _ hb, unique_marked_limit C _ hm,
    he, ?_, hh, hd, ?_⟩
  · filter_upwards [hg] with t ht
    exact ⟨ht.1, ciSup_le ht.2⟩
  intro τ hτ hn
  have ht : Tendsto τ atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨hτ, hn⟩
  exact ⟨he.comp ht, hh.comp ht, hd.comp ht⟩

end MMPCheck
