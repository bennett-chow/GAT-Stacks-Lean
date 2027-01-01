/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Logic.Relation

/-! The finite-chain criterion for connectedness of a compact metric space.
The compactness hypothesis in the reverse implication is essential. -/

noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace Metric
variable {X : Type*} [MetricSpace X]

/-- Any two points of a preconnected metric space are joined by a finite
chain with successive distances at most any prescribed positive epsilon. -/
theorem reflTransGen_dist_le [PreconnectedSpace X] {ε : ℝ} (hε : 0 < ε) (x y : X) :
    Relation.ReflTransGen (fun a b : X => dist a b ≤ ε) x y := by
  let P : X → X → Prop := Relation.ReflTransGen (fun a b : X => dist a b ≤ ε)
  apply PreconnectedSpace.induction₂' P
  · intro z
    filter_upwards [ball_mem_nhds z hε] with w hw
    refine ⟨Relation.ReflTransGen.single ?_, Relation.ReflTransGen.single ?_⟩
    · simpa only [dist_comm] using (show dist w z < ε from hw).le
    · exact (show dist w z < ε from hw).le
  · exact ⟨fun _ _ _ hab hbc => hab.trans hbc⟩

/-- A nonempty compact metric space is connected exactly when every pair of
points can be joined by arbitrarily fine finite chains. This is the topological
claim used in the proof of CJN Theorem 4.2, stated with the standard reflexive
transitive closure rather than an arbitrary path-length bound. -/
theorem connectedSpace_iff_fine_chains [CompactSpace X] [Nonempty X] :
    ConnectedSpace X ↔ ∀ ε : ℝ, 0 < ε → ∀ x y : X,
      Relation.ReflTransGen (fun a b : X => dist a b ≤ ε) x y := by
  constructor
  · intro h
    let : ConnectedSpace X := h
    exact fun ε hε x y => reflTransGen_dist_le hε x y
  · intro h
    apply connectedSpace_iff_clopen.mpr
    refine ⟨inferInstance, ?_⟩
    intro U hU
    by_cases hempty : U = ∅
    · exact Or.inl hempty
    right
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨r, hr, hsep⟩ := exists_pos_forall_lt_edist hU.isClosed.isCompact
      hU.isOpen.isClosed_compl disjoint_compl_right
    apply eq_univ_of_forall
    intro y
    have hchain := h r (by exact_mod_cast hr) x y
    induction hchain with
    | refl => exact hx
    | @tail b c _ hbc ih =>
      by_contra hc
      have he : edist b c ≤ (r : ℝ≥0∞) := by
        simpa only [edist_dist, ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hbc
      exact (not_le_of_gt (hsep b ih c hc)) he

end Metric
