/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CompactChartSequence
import Mathlib.Topology.Compactness.Lindelof

/-! # A single sequence for an entire regular region

Select a countable cover by the interiors of images. On those charts
use a compact product of closures of families of continuous functions.
The resulting sequence determines values on the entire region, even
on patches outside the selected cover.
-/

open Set Filter Function
open scoped Topology BoundedContinuousFunction

namespace Real

variable {E I : Type*} [TopologicalSpace E] {K : I → Set E} {f : I → ℕ → E → ℝ}

/-- Package compactness for one member of a possibly varying family
of compact domains. There is no common bound across the family. -/
theorem chart_compact_range {S : Set E} {g : ℕ → E → ℝ}
    (hk : IsCompact S) (hc : Equicontinuous (fun j (x : S) => g j x))
    {B : ℝ} (bound : ∀ j, ∀ x ∈ S, ‖g j x‖ ≤ B) :
    ∃ F : ℕ → S →ᵇ ℝ, IsCompact (closure (range F)) ∧ ∀ j (x : S), F j x = g j x := by
  let := isCompact_iff_compactSpace.mp hk
  let seq : ℕ → S →ᵇ ℝ := fun j =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => g j x, hc.continuous j⟩
  refine ⟨seq, ?_, fun _ _ => rfl⟩
  apply BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall 0 B)
  · rintro _ x ⟨j, rfl⟩
    change g j x ∈ Metric.closedBall (0 : ℝ) B
    simpa using bound j x x.property
  · let idx : range seq → ℕ := fun w => w.property.choose
    have eq : (fun w : range seq => ((w.val : S →ᵇ ℝ) : S → ℝ)) =
        (fun w : range seq => fun x : S => g (idx w) x) := by
      funext w
      have h : seq (idx w) = w.val := w.property.choose_spec
      exact congrArg (fun q : S →ᵇ ℝ => (q : S → ℝ)) h.symm
    rw [eq]
    exact hc.comp idx

/-- Countability is used for sequential extraction in the product.
The compact sets of functions and the domains may depend on the chart. -/
theorem countable_patch_sequence [Countable I] (hk : ∀ i, IsCompact (K i))
    (hc : ∀ i, Equicontinuous (fun j (x : K i) => f i j x))
    (bound : ∀ i, ∃ B, ∀ j, ∀ x ∈ K i, ‖f i j x‖ ≤ B) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ i, ∀ x ∈ K i, ∃ y,
      Tendsto (fun j => f i (m j) x) atTop (𝓝 y) := by
  choose B hb using bound
  choose A compact values using fun i => chart_compact_range (hk i) (hc i) (hb i)
  let seq : ℕ → ∀ i, (K i) →ᵇ ℝ := fun j i => A i j
  have prod := isCompact_univ_pi compact
  obtain ⟨g, _, m, strict, lim⟩ := prod.tendsto_subseq (x := seq)
    (fun j i _ => subset_closure ⟨j, rfl⟩)
  refine ⟨m, strict, fun i x hx => ⟨g i ⟨x, hx⟩, ?_⟩⟩
  have ti : Tendsto (fun j => A i (m j)) atTop (𝓝 (g i)) := tendsto_pi_nhds.mp lim i
  have tv := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ti).tendsto_at
    (⟨x, hx⟩ : K i)
  simpa only [values] using tv

/-- Choose a subsequence with a common pointwise limit on a Lindelöf
region. Only the interiors of the patch images must cover it. -/
theorem regular_subsequence {Y : Type*} [TopologicalSpace Y] {R : Set Y}
    (hR : IsLindelof R) {W : ℕ → Y → ℝ} {p : I → E → Y}
    (cover : R ⊆ ⋃ i, interior (p i '' K i)) (hk : ∀ i, IsCompact (K i))
    (hc : ∀ i, Equicontinuous (fun j (z : K i) => W j (p i z)))
    (bound : ∀ i, ∃ B, ∀ j, ∀ z ∈ K i, ‖W j (p i z)‖ ≤ B) :
    ∃ (m : ℕ → ℕ) (u : Y → ℝ), StrictMono m ∧
      ∀ y ∈ R, Tendsto (fun j => W (m j) y) atTop (𝓝 (u y)) := by
  obtain ⟨s, cs, sub⟩ := hR.elim_countable_subcover _ (fun _ => isOpen_interior) cover
  let := cs.to_subtype
  obtain ⟨m, strict, lim⟩ := countable_patch_sequence
    (K := fun i : s => K i) (f := fun i j z => W j (p i z))
    (fun i => hk i) (fun i => hc i) (fun i => bound i)
  refine ⟨m, fun y => limUnder atTop (fun j => W (m j) y), strict, ?_⟩
  intro y hy
  obtain ⟨i, hi, hz⟩ := mem_iUnion₂.mp (sub hy)
  obtain ⟨z, hzk, rfl⟩ := interior_subset hz
  exact tendsto_nhds_limUnder (lim ⟨i, hi⟩ z hzk)

end Real
