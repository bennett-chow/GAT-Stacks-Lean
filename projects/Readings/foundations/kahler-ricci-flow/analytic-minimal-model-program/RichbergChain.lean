/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RichbergReplace
import RicciFlow.Analysis.Elliptic.UniformIncrements

/-! # Successive local replacements

At step i spend the decrease in a prescribed positive remainder.
A later replacement may meet an earlier core. It must then preserve
the smoothness already obtained there.
-/

open Filter Set
open scoped Topology

namespace Real

variable {Y : Type*} [TopologicalSpace Y]

/-- A cover by open cores with closed supports locally finite on U.
At every stage a candidate must be available for the current function,
with any prescribed positive accuracy. -/
structure HasRichbergCover (U : Set Y) (P S : Y → (Y → ℝ) → Prop)
    (core K O : ℕ → Set Y) : Prop where
  cover : ∀ y ∈ U, ∃ i, y ∈ core i
  regular : ∀ i, K i ⊆ U
  tail : ∀ y ∈ U, ∃ i, ∀ᶠ z in 𝓝 y, ∀ j ≥ i, z ∉ K j
  local_step : ∀ (i : ℕ) (u : Y → ℝ), Continuous u → (∀ y ∈ U, P y u) →
    ∀ ε : ℝ, 0 < ε → ∃ (v : Y → ℝ) (δ : ℝ), IsRichbergPatch P S u v (core i) (K i) (O i) δ ε

/-- Each term has the required global continuity and strictness.
The next term is obtained by a single local change. -/
structure IsRichbergChain (U : Set Y) (P S : Y → (Y → ℝ) → Prop)
    (core K O : ℕ → Set Y) (r : ℕ → ℝ) (w : ℕ → Y → ℝ) : Prop where
  cont : ∀ i, Continuous (w i)
  strict : ∀ i, ∀ y ∈ U, P y (w i)
  step : ∀ i, ∃ (v : Y → ℝ) (δ : ℝ),
    IsRichbergPatch P S (w i) v (core i) (K i) (O i) δ (r i - r (i + 1)) ∧
      w (i + 1) = richbergReplace (w i) v (O i) δ

variable {P S : Y → (Y → ℝ) → Prop} {U : Set Y} {core K O : ℕ → Set Y}
  {r : ℕ → ℝ} {u : Y → ℝ} {w : ℕ → Y → ℝ}

/-- Build the sequence by recursion in the class of continuous
functions satisfying the strict condition on U. -/
theorem HasRichbergCover.chain (patches : HasRichbergCover U P S core K O)
    (hp : IsMaxStableGerm P) (hu : Continuous u) (strict : ∀ y ∈ U, P y u)
    (drop : ∀ i, r (i + 1) < r i) :
    ∃ w, w 0 = u ∧ IsRichbergChain U P S core K O r w := by
  let D := {f : Y → ℝ // Continuous f ∧ ∀ y ∈ U, P y f}
  have nextStep (i : ℕ) (f : D) : ∃ g : D, ∃ (v : Y → ℝ) (δ : ℝ),
      IsRichbergPatch P S f.val v (core i) (K i) (O i) δ (r i - r (i + 1)) ∧
        g.val = richbergReplace f.val v (O i) δ := by
    obtain ⟨v, δ, h⟩ := patches.local_step i f.val f.property.1 f.property.2 _
      (sub_pos.mpr (drop i))
    exact ⟨⟨_, h.continuous f.property.1, h.preserves hp f.property.2⟩, v, δ, h, rfl⟩
  choose T ht using nextStep
  let W : ℕ → D := Nat.rec (motive := fun _ => D) ⟨u, hu, strict⟩ T
  exact ⟨fun i => (W i).val, rfl, fun i => (W i).property.1, fun i => (W i).property.2,
    fun i => ht i (W i)⟩

/-- The single-patch bounds give the error estimate for the chain. -/
theorem IsRichbergChain.control (h : IsRichbergChain U P S core K O r w)
    (hr : ∀ i, 0 ≤ r i) (lim : Tendsto r atTop (𝓝 0)) : HasControlledIncrements w r := by
  refine ⟨hr, lim, fun i y => ?_⟩
  obtain ⟨v, δ, patch, eq⟩ := h.step i
  rw [eq]
  exact patch.bounds y

/-- Once a point is in a core, it is smooth at every later stage. -/
theorem IsRichbergChain.retains (h : IsRichbergChain U P S core K O r w)
    (hs : IsMaxStableGerm S) {y : Y} {i : ℕ} (hi : y ∈ core i) (j : ℕ) (hj : i + 1 ≤ j) :
    S y (w j) := by
  induction j, hj using Nat.le_induction with
  | base =>
    obtain ⟨v, δ, patch, eq⟩ := h.step i
    rw [eq]
    exact patch.improves hs y (Or.inl hi)
  | succ j _ ih =>
    obtain ⟨v, δ, patch, eq⟩ := h.step j
    rw [eq]
    exact patch.improves hs y (Or.inr ih)

/-- The replacement at step i fixes every point outside its support. -/
theorem IsRichbergChain.fixes (h : IsRichbergChain U P S core K O r w)
    {y : Y} {i : ℕ} (hi : y ∉ K i) : w (i + 1) y = w i y := by
  obtain ⟨v, δ, patch, eq⟩ := h.step i
  rw [eq]
  exact (patch.outside hi).eq_of_nhds.symm

end Real
