/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.Connected.Clopen

/-! # Connected paths stay on a retained open sheet -/
open Set
namespace RicciFlow.Topology

/-- An open sheet of an injective product map is relatively closed over its
base domain. A connected continuous family projecting into that domain and
meeting the sheet therefore stays on the same sheet. -/
theorem mapsTo_open_sheet_of_connected
    {M N A S : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace A] [T1Space A] [TopologicalSpace S] [PreconnectedSpace S]
    {U : Set M} {V : Set N} (hV : IsOpen V)
    {j : N → M × A} (hj : Continuous j) (hinj : Function.Injective j)
    (c : A) (i : U → N)
    (hi : ∀ x : U, i x ∈ V)
    (hji : ∀ x : U, j (i x) = (x.val, c))
    (hVj : ∀ q ∈ V, (j q).2 = c)
    {f : S → N} (hf : Continuous f)
    (hproj : ∀ s, (j (f s)).1 ∈ U)
    (hmeet : ∃ s, f s ∈ V) : ∀ s, f s ∈ V := by
  have heq : f ⁻¹' V = {s | (j (f s)).2 = c} := by
    ext s
    constructor
    · exact fun hs => hVj (f s) hs
    · intro hs
      let x : U := ⟨(j (f s)).1, hproj s⟩
      have hid : i x = f s := hinj (by rw [hji]; exact Prod.ext rfl hs.symm)
      change f s ∈ V
      simpa only [hid] using hi x
  have hc : IsClopen (f ⁻¹' V) := ⟨by
    rw [heq]
    exact isClosed_singleton.preimage ((hj.comp hf).snd), hV.preimage hf⟩
  have hu := hc.eq_univ hmeet
  intro s
  change s ∈ f ⁻¹' V
  rw [hu]
  trivial

end RicciFlow.Topology
