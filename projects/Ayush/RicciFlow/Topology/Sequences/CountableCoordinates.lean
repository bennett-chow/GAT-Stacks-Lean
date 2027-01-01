/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Sequences
/-! # Sequential extraction on countably many coordinates -/
open Set Filter TopologicalSpace
open scoped Topology
/-- A pointwise cluster point is the limit of one subsequence on any prescribed
countable set of coordinates. Coordinate spaces may differ and need only be first countable. -/
theorem MapClusterPt.exists_subseq_tendsto_on_countable
    {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, FirstCountableTopology (X i)]
    {f : ℕ → ∀ i, X i} {D : ∀ i, X i}
    (hD : MapClusterPt D atTop f) {S : Set ι} (hS : S.Countable) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ t ∈ S, Tendsto (fun n => f (φ n) t) atTop (𝓝 (D t)) := by
  let : Countable S := hS.to_subtype
  let res : (∀ i, X i) → ∀ i : S, X i := fun g i => g i
  have hres : Continuous res := continuous_pi (fun i => continuous_apply i.val)
  obtain ⟨φ,hφ,hlim⟩ := (hD.continuousAt_comp hres.continuousAt).tendsto_subseq
  refine ⟨φ,hφ,?_⟩
  intro t ht
  exact (tendsto_pi_nhds.mp hlim) ⟨t,ht⟩
