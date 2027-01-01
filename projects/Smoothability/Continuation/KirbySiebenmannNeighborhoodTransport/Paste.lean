import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.ContinuousMap.Basic

/-! Replacing an open piece of an arbitrary total space with support closed in the base. -/
noncomputable section
open Set Filter Topology
namespace Smoothability

/-- Replace a base-saturated open neighborhood along a closed base support. No product
trivialization of the entire old total space is required. The new map agrees with the
given local replacement on the entire open piece and with the old map off the support. -/
theorem exists_openEmbedding_replacing_open_piece {A Y X B : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace B]
    (k : A → Y) (hk : IsOpenEmbedding k) (p : C(Y, B)) (π : X → B)
    (f : C(Y, X)) (hf : IsOpenEmbedding f) (hfp : ∀ z, π (f z) = p z)
    (g : C(A, X)) (hg : IsOpenEmbedding g) (hgp : ∀ z, π (g z) = p (k z))
    (S : Set B) (hS : IsClosed S) (hsat : ∀ y, p y ∈ S → y ∈ range k)
    (he : ∀ z, p (k z) ∉ S → g z = f (k z)) :
    ∃ H : C(Y, X), IsOpenEmbedding H ∧ (∀ z, π (H z) = p z) ∧
      (∀ z, p z ∉ S → H z = f z) ∧ ∀ z, H (k z) = g z := by
  classical
  let H (y : Y) := if h : y ∈ range k then g h.choose else f y
  have hinner (z : A) : H (k z) = g z := by
    have h : k z ∈ range k := ⟨z, rfl⟩
    change (if h' : k z ∈ range k then g h'.choose else f (k z)) = g z
    rw [dite_eq_left h, hk.injective h.choose_spec]
  have houter (y : Y) (hy : p y ∉ S) : H y = f y := by
    by_cases h : y ∈ range k
    · obtain ⟨z, rfl⟩ := h
      exact (hinner z).trans (he z hy)
    · exact dite_eq_right h
  have hbase (y : Y) : π (H y) = p y := by
    by_cases h : y ∈ range k
    · obtain ⟨z, rfl⟩ := h
      rw [hinner, hgp]
    · rw [houter y (fun hs => h (hsat y hs)), hfp]
  have hinj : Function.Injective H := by
    intro x y hxy
    have hb : p x = p y := (hbase x).symm.trans ((congrArg π hxy).trans (hbase y))
    by_cases hx : p x ∈ S
    · obtain ⟨v, rfl⟩ := hsat x hx
      obtain ⟨w, rfl⟩ := hsat y (hb ▸ hx)
      exact congrArg k (hg.injective ((hinner v).symm.trans (hxy.trans (hinner w))))
    · exact hf.injective ((houter x hx).symm.trans (hxy.trans (houter y (hb ▸ hx))))
  have hcomp : H ∘ k = (g : A → X) := funext hinner
  have hn (y : Y) : Filter.map H (𝓝 y) = 𝓝 (H y) := by
    by_cases h : y ∈ range k
    · obtain ⟨z, rfl⟩ := h
      rw [← hk.map_nhds_eq z, Filter.map_map, hcomp, hg.map_nhds_eq, hinner]
    · have hs : p y ∉ S := fun hx => h (hsat y hx)
      have hloc : H =ᶠ[𝓝 y] f := Filter.mem_of_superset
        ((hS.isOpen_compl.preimage p.continuous).mem_nhds hs) (fun z hz => houter z hz)
      exact (Filter.map_congr hloc).trans
        ((hf.map_nhds_eq y).trans (congrArg nhds hloc.eq_of_nhds.symm))
  have hc : Continuous H := continuous_iff_continuousAt.mpr fun y => (hn y).le
  exact ⟨⟨H, hc⟩, IsOpenEmbedding.of_continuous_injective_isOpenMap hc hinj
    (isOpenMap_iff_nhds_le.mpr fun y => (hn y).ge), hbase, houter, hinner⟩

end Smoothability
