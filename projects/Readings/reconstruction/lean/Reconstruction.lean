/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.ThreeManifold.PartialRealizationBlockCount
import DifferentialGeometry.Topology.ThreeManifold.CutCapConnectedSumTopology
import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardClassification

/-!
# Two proofs accompanying Chapter 15

The first proof follows the two necks of Figure 15.2 in the marked graph.
The second identifies any discarded component on the forward side of Figure 15.3.
The book edition uses DifferentialGeometry at bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
-/

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

/-- Two distinct necks between the same two distinct pieces give cycle rank zero
after the first gluing and one after the second. Either labeling of the ends is allowed. -/
theorem MarkedManifoldGraph.blockExponent_parallelPair (G : MarkedManifoldGraph.{u})
    (p q : G.Edge) (hne : q ≠ p) (hdistinct : G.source p ≠ G.target p)
    (hparallel : s(G.source q, G.target q) = s(G.source p, G.target p)) :
    G.blockExponent {p} (G.source p) = 0 ∧
      G.blockExponent (insert q {p}) (G.source p) = 1 := by
  -- Before restoring p, its two ends lie in different components.
  have hseparate : ¬ (G.processedGraph ∅).Reachable (G.source p) (G.target p) := by
    simpa only [MarkedManifoldGraph.processedGraph, Finset.sup_empty,
      SimpleGraph.reachable_bot] using hdistinct
  have hfirst : G.blockExponent {p} (G.source p) = 0 := by
    simpa [G.blockExponent_empty] using
      G.blockExponent_insert_of_not_reachable_of_reachable_ends ∅ p (by simp)
        hseparate (G.source p) (Or.inl (.refl _))
  -- The restored neck p now connects the ends of q, in either order.
  have hp : (G.processedGraph {p}).Reachable (G.source p) (G.target p) := by
    simpa using G.reachable_source_target_insert ∅ p
  have hends : (G.processedGraph {p}).Reachable (G.source q) (G.target q) ∧
      (G.processedGraph {p}).Reachable (G.source p) (G.source q) := by
    rcases Sym2.eq_iff.mp hparallel with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rw [hs, ht]
      exact ⟨hp, .refl _⟩
    · rw [hs, ht]
      exact ⟨hp.symm, hp⟩
  refine ⟨hfirst, ?_⟩
  rw [G.blockExponent_insert_of_reachable_of_mem {p} q (by simpa using hne)
    hends.1 (G.source p) hends.2, hfirst]

/-- In a controlled finite cut-and-cap history with simply connected initial components,
every discarded component is diffeomorphic to the standard three-sphere.
The final slice may still contain surviving components. -/
theorem FiniteCutCapTrace.discarded_diffeomorph_standardThreeSphere
    (T : FiniteCutCapTrace.{u}) (hcontrol : T.poincareControlled)
    (h0 : ∀ C : ConnectedComponents (T.stage 0).Carrier,
      SimplyConnectedSpace ((T.stage 0).component C).Carrier)
    (i : Fin T.eventCount) (C : ConnectedComponents (T.transition i).discarded.Carrier) :
    Nonempty (((T.transition i).discarded.component C).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      standardThreeSphereLift.{u}.Carrier) := by
  let := T.discarded_simplyConnectedSpace h0 i C
  exact exists_diffeomorph_standardThreeSphere_of_isPoincareStandard
    (T.discarded_poincareStandard hcontrol i C)

end DifferentialGeometry.Topology
