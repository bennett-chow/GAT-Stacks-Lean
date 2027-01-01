import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Constructions.SumProd

/-! Pasting jointly open fiber parametrizations on an actual open base collar. -/
noncomputable section
open Topology Filter Set
namespace Smoothability

/-- Two open embeddings over the same injective base coordinate glue when they agree on
whole fibers on the open overlap. The result is an open embedding into the same total space. -/
theorem exists_pasted_fiber_openEmbedding {P E X B : Type*} [TopologicalSpace P]
    [TopologicalSpace E] [TopologicalSpace X] (π : X → B) (k : P → B)
    (hk : Function.Injective k) (g h : C(P × E, X)) (hg : IsOpenEmbedding g)
    (hh : IsOpenEmbedding h) (hgp : ∀ z, π (g z) = k z.1) (hhp : ∀ z, π (h z) = k z.1)
    (S T : Set P) (hS : IsOpen S) (hT : IsOpen T) (hcov : ∀ p, p ∈ S ∨ p ∈ T)
    (heq : ∀ p ∈ S, p ∈ T → ∀ x, g (p, x) = h (p, x)) :
    ∃ q : C(P × E, X), IsOpenEmbedding q ∧ (∀ z, π (q z) = k z.1) ∧
      (∀ p ∈ S, ∀ x, q (p, x) = g (p, x)) ∧ ∀ p ∈ T, ∀ x, q (p, x) = h (p, x) := by
  classical
  let q (z : P × E) := if z.1 ∈ S then g z else h z
  have hleft (p : P) (hp : p ∈ S) (x : E) : q (p, x) = g (p, x) := ite_eq_left hp
  have hright (p : P) (hp : p ∈ T) (x : E) : q (p, x) = h (p, x) := by
    by_cases hs : p ∈ S
    · exact (hleft p hs x).trans (heq p hs hp x)
    · exact ite_eq_right hs
  have hp (z : P × E) : π (q z) = k z.1 := by
    rcases hcov z.1 with hz | hz
    · rw [show q z = g z from hleft z.1 hz z.2, hgp]
    · rw [show q z = h z from hright z.1 hz z.2, hhp]
  have hinj : Function.Injective q := by
    rintro ⟨p, x⟩ ⟨p', x'⟩ he
    have hbase : p = p' := hk ((hp (p, x)).symm.trans ((congrArg π he).trans (hp (p', x'))))
    subst p'
    rcases hcov p with hs | ht
    · exact hg.injective ((hleft p hs x).symm.trans (he.trans (hleft p hs x')))
    · exact hh.injective ((hright p ht x).symm.trans (he.trans (hright p ht x')))
  have hn (z : P × E) : Filter.map q (𝓝 z) = 𝓝 (q z) := by
    rcases hcov z.1 with hz | hz
    · have ha : q =ᶠ[𝓝 z] g :=
        Filter.mem_of_superset ((hS.preimage continuous_fst).mem_nhds hz)
          (fun w hw => hleft w.1 hw w.2)
      exact (Filter.map_congr ha).trans
        ((hg.map_nhds_eq z).trans (congrArg nhds ha.eq_of_nhds.symm))
    · have ha : q =ᶠ[𝓝 z] h :=
        Filter.mem_of_superset ((hT.preimage continuous_fst).mem_nhds hz)
          (fun w hw => hright w.1 hw w.2)
      exact (Filter.map_congr ha).trans
        ((hh.map_nhds_eq z).trans (congrArg nhds ha.eq_of_nhds.symm))
  have hc : Continuous q := continuous_iff_continuousAt.mpr (fun z => (hn z).le)
  exact ⟨⟨q, hc⟩, IsOpenEmbedding.of_continuous_injective_isOpenMap hc hinj
    (isOpenMap_iff_nhds_le.mpr fun z => (hn z).ge), hp, hleft, hright⟩

end Smoothability
