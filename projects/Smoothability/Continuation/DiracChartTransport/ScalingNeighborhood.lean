import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.GroupWithZero.Action.Defs

/-! # Uniform neighborhoods for scaling in an original chart

A compact set of scalar times admits one open parameter neighborhood whose scaled
points stay in the source of the given chart and in a prescribed open image set.
-/

open Set

namespace OpenPartialHomeomorph

/-- A compact family of scalings of the zero section stays in a prescribed chart
neighborhood after restricting the parameters to one open neighborhood. The chart
itself is unchanged. No nonemptiness assumption on the scalar set is required. -/
theorem exists_scaling_neighborhood
    {X E Y : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Y]
    [Zero E] [SMulZeroClass ℝ E] [ContinuousSMul ℝ E]
    (χ : OpenPartialHomeomorph (X × E) Y) (x₀ : X)
    (hx : (x₀, 0) ∈ χ.source) {V : Set Y} (hV : IsOpen V)
    (hχV : χ (x₀, 0) ∈ V) {K : Set ℝ} (hK : IsCompact K) :
    ∃ W : Set (X × E), IsOpen W ∧ (x₀, 0) ∈ W ∧ W ⊆ χ.source ∧
      ∀ p ∈ W, ∀ t ∈ K,
        (p.1, t • p.2) ∈ χ.source ∧ χ (p.1, t • p.2) ∈ V := by
  let R : (X × E) × ℝ → X × E := fun q => (q.1.1, q.2 • q.1.2)
  have hR : Continuous R :=
    continuous_fst.fst.prodMk (continuous_snd.smul continuous_fst.snd)
  let N : Set (X × E) := χ.source ∩ χ ⁻¹' V
  have hN : IsOpen N := χ.isOpen_inter_preimage hV
  have hcenter (t : ℝ) : R ((x₀, 0), t) ∈ N := by
    simpa only [R, smul_zero] using (show (x₀, 0) ∈ N from ⟨hx, hχV⟩)
  have hprod : ({(x₀, 0)} : Set (X × E)) ×ˢ K ⊆ R ⁻¹' N := by
    rintro ⟨p, t⟩ ⟨hp, _⟩
    rcases mem_singleton_iff.mp hp with rfl
    exact hcenter t
  obtain ⟨W₀, T, hW₀, _, hpoint, hKT, hWT⟩ :=
    generalized_tube_lemma isCompact_singleton hK (hN.preimage hR) hprod
  refine ⟨W₀ ∩ χ.source, hW₀.inter χ.open_source,
    ⟨hpoint (mem_singleton (x₀, 0)), hx⟩, inter_subset_right, ?_⟩
  intro p hp t ht
  exact hWT (show (p, t) ∈ W₀ ×ˢ T from ⟨hp.1, hKT ht⟩)

end OpenPartialHomeomorph
