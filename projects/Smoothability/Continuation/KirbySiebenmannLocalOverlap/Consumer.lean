import Continuation.KirbySiebenmannLocalOverlap.All

/-! On the uniform overlap ball the original coordinate transition distinguishes fiber vectors. -/
noncomputable section
open Smoothability IndexTheory.Donaldson TopologicalSpace
variable {M : Type*} [TopologicalSpace M]

example (c d : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
    (topologicalDiagonalProjection (M := M))) (b : ↥(c.baseSet ⊓ d.baseSet)) :
    ∃ W : Opens ↥(c.baseSet ⊓ d.baseSet), b ∈ W ∧ ∃ a > 0,
      ∀ (y : W) (v w : Model4), ‖v‖ ≤ a → ‖w‖ ≤ a →
        ((d.chart (c.chart.symm (y.val.val, v))).2 = (d.chart (c.chart.symm (y.val.val, w))).2 ↔
          v = w) := by
  obtain ⟨W, hb, a, ha, A, he, hv⟩ := exists_local_diagonal_overlap_openEmbedding_family c d b
  refine ⟨W, hb, a, ha, fun y v w hv' hw => ?_⟩
  rw [(hv y v hv').2, (hv y w hw).2]
  exact (he y).1.injective.eq_iff
