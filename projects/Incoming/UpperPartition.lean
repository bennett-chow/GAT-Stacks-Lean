/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu upper distance argument.
-/
import RicciFlow.Analysis.Metric.LocalSlope
import Mathlib.Topology.UnitInterval

/-! # The upper distance estimate from individual regular charts

The neighborhoods may shrink as C decreases to 1. Only after choosing
the path and a finite partition are the finitely many times compared.
-/

open Metric Set Filter
open scoped Topology

namespace MMPCheck

/-- The intrinsic terminal distance permits replacement of an arbitrary
almost minimizing path by finitely many chart comparisons. No uniform
time of comparison over all endpoint pairs of a chart is assumed. -/
theorem upper_partition {G Y : Type*} [TopologicalSpace G] [MetricSpace Y]
    {b : G → Y} {Z : ℝ → Type*} [∀ t, MetricSpace (Z t)] {a : ∀ t, G → Z t}
    (paths : HasShortCurves b)
    (charts : ∀ C : ℝ, 1 < C → ∀ x : G, ∃ U : Set G, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (a t y) (a t z) ≤ C ^ 2 * dist (b y) (b z) + ε) :
    ∀ x y, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (a t x) (a t y) ≤ dist (b x) (b y) + ε := by
  intro x y ε hε
  let D := dist (b x) (b y)
  have approx : Tendsto (fun r : ℝ => (1 + r) ^ 2 * (D + r) + r) (𝓝[>] 0) (𝓝 D) := by
    have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((h.const_add 1).pow 2).mul (h.const_add D)).add h
  have near : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, close⟩ := (near.and
    (approx.eventually (gt_mem_nhds (lt_add_of_pos_right D hε)))).exists
  have pos : 0 < r := hr
  let C := 1 + r
  choose U ho mem cmp using charts C (by unfold C; linarith)
  obtain ⟨T, γ, hT, len, cont, lip, hx, hy⟩ := paths x y r pos
  let V := fun z => (fun s : Icc 0 T => γ s) ⁻¹' U z
  have op (z) : IsOpen (V z) := (ho z).preimage (cont.comp continuous_subtype_val)
  obtain ⟨s, left, mono, ⟨N, stop⟩, sub⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hT op
      (fun t _ => mem_iUnion.mpr ⟨γ t, mem _⟩)
  have reach (j : ℕ) : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      dist (a t x) (a t (γ (s j))) ≤ C ^ 2 * (s j : ℝ) + δ := by
    induction j with
    | zero =>
      intro δ hd
      refine Eventually.of_forall fun t => ?_
      rw [left, hx, dist_self, mul_zero, zero_add]
      exact hd.le
    | succ j prev =>
      intro δ hd
      obtain ⟨z, hz⟩ := sub j
      have le : s j ≤ s (j + 1) := mono (Nat.le_succ j)
      have h₁ : γ (s j) ∈ U z := hz (left_mem_Icc.mpr le)
      have h₂ : γ (s (j + 1)) ∈ U z := hz (right_mem_Icc.mpr le)
      have d : dist (b (γ (s j))) (b (γ (s (j + 1)))) ≤
          (s (j + 1) : ℝ) - (s j : ℝ) := by
        have ht : (s j : ℝ) ≤ (s (j + 1) : ℝ) := le
        have h := lip.dist_le_mul (s j) (s (j + 1))
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht)] at h
        simpa [Function.comp_def] using h
      filter_upwards [prev (δ / 2) (half_pos hd),
        cmp z _ h₁ _ h₂ (δ / 2) (half_pos hd)] with t p q
      linarith only [dist_triangle (a t x) (a t (γ (s j))) (a t (γ (s (j + 1)))), p, q,
        mul_le_mul_of_nonneg_left d (sq_nonneg C)]
  filter_upwards [reach N r pos] with t bound
  rw [stop N le_rfl, hy] at bound
  exact bound.trans ((add_le_add (mul_le_mul_of_nonneg_left len (sq_nonneg C))
    (le_refl r)).trans (le_of_lt close))

end MMPCheck
