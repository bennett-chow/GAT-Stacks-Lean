/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.IsLocalHomeomorph.CompactBranches
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Field

/-! # Actual fiber sums and finite inverse-branch formulas -/

noncomputable section
open Set Function

/-- The finite-support sum of weights over the actual fiber. For compactly
supported weights and a local homeomorphism, finite support is proved below
rather than assumed or inferred from the totalized sum notation. -/
def Function.fiberSum {X Y A : Type*} [AddCommMonoid A]
    (f : X → Y) (w : X → A) (y : Y) : A := by
  classical
  exact ∑ᶠ x, if f x = y then w x else 0

namespace IsLocalHomeomorph
variable {X Y A : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommMonoid A] {f : X → Y} {w : X → A}

/-- A finite family of disjoint inverse branches capturing the support computes
exactly the actual fiber sum. Branch points outside the support contribute zero. -/
theorem fiberSum_eq_sum_inverseBranches (s : Finset X) (e : X → OpenPartialHomeomorph X Y)
    {V : Set Y} (he : ∀ x ∈ s, f = e x ∧ V ⊆ (e x).target)
    (hd : (s : Set X).PairwiseDisjoint (fun x => (e x).source))
    (hc : ∀ z ∈ support w, f z ∈ V → ∃ x ∈ s, z ∈ (e x).source)
    {y : Y} (hy : y ∈ V) : fiberSum f w y = ∑ x ∈ s, w ((e x).symm y) := by
  classical
  let b (x : X) := (e x).symm y
  have hb (x : X) (hx : x ∈ s) : b x ∈ (e x).source :=
    (e x).map_target ((he x hx).2 hy)
  have hfb (x : X) (hx : x ∈ s) : f (b x) = y := by
    rw [(he x hx).1]
    exact (e x).right_inv ((he x hx).2 hy)
  have hbinj : Set.InjOn b (s : Set X) := by
    intro x hx z hz heq
    by_contra hne
    exact Set.disjoint_left.mp (hd hx hz hne) (hb x hx) (heq ▸ hb z hz)
  have hs : support (fun z => if f z = y then w z else 0) ⊆ s.image b := by
    intro z hz
    have hzy : f z = y := by
      by_contra hn
      exact hz (ite_eq_right hn)
    have hzw : z ∈ support w := by simpa only [mem_support, ite_eq_left hzy] using hz
    obtain ⟨x, hx, hzx⟩ := hc z hzw (hzy ▸ hy)
    apply Finset.mem_image.mpr
    refine ⟨x, hx, ?_⟩
    change (e x).symm y = z
    rw [← hzy, (he x hx).1]
    exact (e x).left_inv hzx
  rw [fiberSum, finsum_eq_sum_of_support_subset _ hs, Finset.sum_image hbinj]
  apply Finset.sum_congr rfl
  intro x hx
  rw [ite_eq_left (hfb x hx)]

/-- Normalizing by the actual nonzero fiber sum gives weights summing to one. -/
theorem sum_normalized_inverseBranch_weights {𝕜 : Type*} [Field 𝕜] {w : X → 𝕜}
    (s : Finset X) (e : X → OpenPartialHomeomorph X Y)
    {V : Set Y} (he : ∀ x ∈ s, f = e x ∧ V ⊆ (e x).target)
    (hd : (s : Set X).PairwiseDisjoint (fun x => (e x).source))
    (hc : ∀ z ∈ support w, f z ∈ V → ∃ x ∈ s, z ∈ (e x).source)
    {y : Y} (hy : y ∈ V) (h0 : fiberSum f w y ≠ 0) :
    (∑ x ∈ s, w ((e x).symm y) / fiberSum f w y) = 1 := by
  rw [← Finset.sum_div, ← fiberSum_eq_sum_inverseBranches s e he hd hc hy, div_self h0]

variable [T2Space Y] [DecidableEq Y]

/-- The actual fiber-weight function has finite support whenever the weights
are supported in a compact set and the map is a local homeomorphism. -/
theorem finite_support_fiberWeight (hf : IsLocalHomeomorph f) {K : Set X}
    (hK : IsCompact K) (hw : support w ⊆ K) (y : Y) :
    (support (fun x => if f x = y then w x else 0)).Finite := by
  classical
  apply (hf.finite_compact_fiber hK y).subset
  intro x hx
  have hxy : f x = y := by
    by_contra hn
    exact hx (ite_eq_right hn)
  exact ⟨hw (by simpa only [mem_support, ite_eq_left hxy] using hx), hxy⟩

end IsLocalHomeomorph
