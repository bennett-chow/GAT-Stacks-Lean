/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the common labels in the paired theorem.
-/
import PairedConclusion

/-! # Comparing distances before completion

A simultaneous cover only needs to be proved on the common regular open.
At a fixed time a finite union of pairs of closed ball conditions is closed.
In particular the extension to the completion uses the same centers and radius.
-/

open Filter Metric GromovHausdorff Set
open scoped Topology

namespace MMPCheck

universe u

variable {G : Type*}

/-- The centers depend on the accuracy alone, and each label must use a
single center for its two distances. -/
def RegularCenters (d : ℝ → G → G → ℝ) (D : G → G → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ (n : ℕ) (u : Fin n → G),
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, ∃ i, d t x (u i) ≤ r ∧ D x (u i) ≤ r

/-- The one-sided upper estimate is pointwise in the two labels. -/
def PairUpper (d : ℝ → G → G → ℝ) (D : G → G → ℝ) : Prop :=
  ∀ x y, ∀ r : ℝ, 0 < r → ∀ᶠ t in 𝓝[>] (0 : ℝ), d t x y ≤ D x y + r

/-- The lower argument may first use the local upper bound at every label. -/
def PairLower [TopologicalSpace G] (d : ℝ → G → G → ℝ) (D : G → G → ℝ) : Prop :=
  (∀ x, ∀ r : ℝ, 0 < r → ∃ U ∈ 𝓝 x, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    ∀ y ∈ U, d t x y ≤ r) →
  ∀ x y, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), D x y < d t x y + ε

variable {X : Type*} [MetricSpace X]

/-- Closed ball conditions pass from the regular labels to the full graph. -/
theorem complete_centers (B : Slice.{u} X) (a : G → B.space) (b : G → X)
    (hd : DenseRange a) (hm : ∀ x, B.map (a x) = b x) {n : ℕ} (v : Fin n → G)
    (r : ℝ) (h : ∀ x, ∃ i, dist (a x) (a (v i)) ≤ r ∧ dist (b x) (b (v i)) ≤ r) :
    ∀ z, ∃ i, dist z (a (v i)) ≤ r ∧ dist (B.map z) (b (v i)) ≤ r := by
  let F := fun i => {z | dist z (a (v i)) ≤ r} ∩ {z | dist (B.map z) (b (v i)) ≤ r}
  have hc : IsClosed (⋃ i, F i) :=
    isClosed_iUnion_of_finite fun _ =>
      (isClosed_le (continuous_id.dist continuous_const) continuous_const).inter
        (isClosed_le (B.continuous.dist continuous_const) continuous_const)
  intro z
  apply mem_iUnion.mp (show z ∈ ⋃ i, F i from ?_)
  refine hd.induction_on z hc ?_
  intro x
  obtain ⟨i, h₁, h₂⟩ := h x
  exact mem_iUnion.mpr ⟨i, h₁, by change dist (B.map (a x)) _ ≤ r; rwa [hm]⟩

variable [Nonempty X] [CompactSpace X]

/-- The graph errors, GH distances, and suprema of whole-fiber diameters
of the actual signed family, including sequences changing sign. -/
def SignedBounds (A B : ℝ → Slice.{u} X) : Prop :=
  markedAt (fun t => (A t).map) (𝓝[<] 0) ∧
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
      Tendsto (R ∘ τ) atTop (𝓝 0)

/-- Transfer the three estimates from the regular distances to the paired
conclusion. The assumptions on the right need only hold near zero. -/
theorem signed_of_labels [TopologicalSpace G] (A B : ℝ → Slice.{u} X)
    (ha : markedAt (fun t => (A t).map) (𝓝[<] 0))
    (a : ∀ t, G → (B t).space) (b : G → X) (cb : Continuous b)
    (d : ℝ → G → G → ℝ) (D : G → G → ℝ)
    (hD : ∀ x y, dist (b x) (b y) = D x y)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), DenseRange (a t) ∧
      (∀ x, (B t).map (a t x) = b x) ∧ (∀ x y, dist (a t x) (a t y) = d t x y))
    (centers : RegularCenters d D) (upper : PairUpper d D) (lower : PairLower d D) :
    SignedBounds A B := by
  refine ⟨ha, paired_conclusion A B ha a b cb (h.mono fun _ ht => ht.2.1) ?_ ?_ ?_⟩
  · intro r hr
    obtain ⟨n, u, he⟩ := centers r hr
    refine ⟨n, u, ?_⟩
    filter_upwards [h, he] with t ht hv
    apply complete_centers (B t) (a t) b ht.1 ht.2.1 u r
    simpa only [ht.2.2, hD] using hv
  · intro x y r hr
    filter_upwards [h, upper x y r hr] with t ht hu
    rwa [ht.2.2, hD]
  intro loc x y ε hε
  have local_d : ∀ x, ∀ r : ℝ, 0 < r → ∃ U ∈ 𝓝 x, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ y ∈ U, d t x y ≤ r := by
    intro z r hr
    obtain ⟨U, hu, hv⟩ := loc z r hr
    refine ⟨U, hu, ?_⟩
    filter_upwards [h, hv] with t ht hw
    simpa only [ht.2.2] using hw
  filter_upwards [h, lower local_d x y ε hε] with t ht hl
  rwa [hD, ht.2.2]

end MMPCheck
