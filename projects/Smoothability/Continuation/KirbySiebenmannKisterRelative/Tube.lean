import Continuation.KirbySiebenmannKisterCollar.NativeChart

/-! A uniform true transition domain over any compact subset of a common original chart base. -/
noncomputable section
open Set Metric Topology TopologicalSpace
namespace Smoothability
open IndexTheory.Donaldson

private theorem compact_product_ball {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E]
    (K : Set P) (hK : IsCompact K) (T : Set (P × E)) (ht : IsOpen T)
    (hsub : K ×ˢ ({0} : Set E) ⊆ T) :
    ∃ W : Opens P, K ⊆ W ∧ ∃ r > 0, ∀ p ∈ W, ∀ v : E, ‖v‖ < r → (p, v) ∈ T := by
  obtain ⟨A, B, hAo, hBo, hKA, h0B, hAB⟩ :=
    generalized_tube_lemma hK (isCompact_singleton (x := (0 : E))) ht hsub
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hBo.mem_nhds (h0B (mem_singleton 0)))
  exact ⟨⟨A, hAo⟩, hKA, r, hr, fun _ hp _ hv => hAB ⟨hp, hball (mem_ball_zero_iff.mpr hv)⟩⟩

/-- Around the entire compact subset one positive model ball lies in the source of the
actual transition into the target chart, in the literal original total space. -/
theorem exists_compact_diagonal_transition_tube {M : Type*} [TopologicalSpace M]
    (c d : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (U : Opens M)
    (hc : U ≤ c.baseSet) (hd : U ≤ d.baseSet) (K : Set U) (hK : IsCompact K) :
    ∃ W : Opens U, K ⊆ W ∧ ∃ r > 0, ∀ (y : W) (v : Model4), ‖v‖ < r →
      c.chart.symm (y.val.val, v) ∈ d.chart.source := by
  let T := (c.inverseOnBase U hc) ⁻¹' d.chart.source
  have ht : IsOpen T := d.chart.open_source.preimage (c.inverseOnBase U hc).continuous
  have hsub : K ×ˢ ({0} : Set Model4) ⊆ T := by
    rintro ⟨y, v⟩ ⟨_, hv⟩
    obtain rfl : v = 0 := mem_singleton_iff.mp hv
    change c.inverseOnBase U hc (y, 0) ∈ d.chart.source
    rw [c.inverseOnBase_zero]
    exact d.section_mem_source y.val (hd y.property)
  obtain ⟨W, hW, r, hr, hball⟩ := compact_product_ball K hK T ht hsub
  refine ⟨W, hW, r, hr, fun y v hv => ?_⟩
  have h : c.inverseOnBase U hc (y.val, v) ∈ d.chart.source := hball y.val y.property v hv
  rwa [c.inverseOnBase_apply] at h

end Smoothability
