import Mathlib.Topology.Sequences

/-! Density from a supplied convergent sequence in the actual subtype topology. -/
namespace Smoothability.DiracH2Completion
open Set Filter
open scoped Topology

theorem denseRange_of_subtype_sequence {S X : Type*} [TopologicalSpace X]
    {p : X → Prop} (f : S → {x // p x})
    (h : ∀ x : {x // p x}, ∃ s : ℕ → S,
      Tendsto (fun n => (f (s n)).val) atTop (𝓝 x.val)) : DenseRange f := by
  intro x
  obtain ⟨s, hs⟩ := h x
  have ht : Tendsto (fun n => f (s n)) atTop (𝓝 x) := tendsto_subtype_rng.mpr hs
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => Set.mem_range_self (s n))

end Smoothability.DiracH2Completion
