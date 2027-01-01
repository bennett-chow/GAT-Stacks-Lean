/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RichbergChain

/-! # Smooth approximation with fixed values on the deleted set

Local finiteness inside U gives actual equality to a finite stage
near each point of U. At points outside U use uniform convergence
on the ambient space. There is no local finiteness requirement there.
-/

open Set Filter
open scoped Topology

namespace Real

variable {Y : Type*} [TopologicalSpace Y] {P S : Y → (Y → ℝ) → Prop}
  {U : Set Y} {core K O : ℕ → Set Y} {u : Y → ℝ} {r : ℕ → ℝ} {w : ℕ → Y → ℝ}

/-- On the deleted set no replacement changes the initial function. -/
theorem IsRichbergChain.fixedLimit (h : IsRichbergChain U P S core K O r w)
    (cover : HasRichbergCover U P S core K O) (inc : HasControlledIncrements w r) :
    EqOn (fun x => ⨆ i, w i x) (w 0) Uᶜ := by
  intro x hx
  exact inc.stable fun j _ => h.fixes (fun hk => hx (cover.regular j hk))

/-- At a regular point, pass both the core stage and the last support
that meets some neighborhood. The limit then agrees locally with a
stage already smooth at this point. -/
theorem IsRichbergChain.regularLimit (h : IsRichbergChain U P S core K O r w)
    (cover : HasRichbergCover U P S core K O) (inc : HasControlledIncrements w r)
    (hp : IsMaxStableGerm P) (hs : IsMaxStableGerm S) {x : Y} (hx : x ∈ U) :
    P x (fun z => ⨆ i, w i z) ∧ S x (fun z => ⨆ i, w i z) := by
  obtain ⟨k, hk⟩ := cover.cover x hx
  obtain ⟨j, hj⟩ := cover.tail x hx
  let N := max (k + 1) j
  have same : w N =ᶠ[𝓝 x] (fun z => ⨆ i, w i z) := by
    filter_upwards [hj] with z hz
    exact (inc.stable (i := N) fun i hi => h.fixes (hz i ((le_max_right _ _).trans hi))).symm
  exact ⟨hp.congr same (h.strict N x hx), hs.congr same (h.retains hs hk N (le_max_left _ _))⟩

/-- Smooth an initially strict continuous function. The increase
is at most ε, and its values on the complement stay fixed. -/
theorem HasRichbergCover.approximate (cover : HasRichbergCover U P S core K O)
    (hp : IsMaxStableGerm P) (hs : IsMaxStableGerm S)
    (hu : Continuous u) (strict : ∀ y ∈ U, P y u) {ε : ℝ} (he : 0 < ε) :
    ∃ v : Y → ℝ, Continuous v ∧ EqOn v u Uᶜ ∧ (∀ x, u x ≤ v x ∧ v x ≤ u x + ε) ∧
      ∀ x ∈ U, P x v ∧ S x v := by
  let b : ℕ → ℝ := fun i => ε * (1 / 2 : ℝ) ^ i
  have drop (i : ℕ) : b (i + 1) < b i := by
    have hi : 0 < b i := by unfold b; positivity
    rw [show b (i + 1) = b i * (1 / 2) by simp only [b, pow_succ, mul_assoc]]
    linarith
  have lim : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul ε
  obtain ⟨seq, start, chain⟩ := cover.chain hp hu strict drop
  have inc := chain.control (fun i => by unfold b; positivity) lim
  refine ⟨_, inc.uniform.continuous (Eventually.of_forall chain.cont).frequently,
    ?_, ?_, fun _ hx => chain.regularLimit cover inc hp hs hx⟩
  · rw [← start]
    exact chain.fixedLimit cover inc
  · intro x
    simpa [start, b] using inc.sandwich 0 x

end Real
