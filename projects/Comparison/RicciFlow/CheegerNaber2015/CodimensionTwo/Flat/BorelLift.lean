import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.MeasureTheory.Measure.Regular

/-! A measurable lift of an open set inside a prescribed open part of a cover. -/

noncomputable section
open Set MeasureTheory TopologicalSpace
open scoped Topology

/-- A local homeomorphism from a second-countable space has a measurable
section over the image of any prescribed open set, with all representatives
chosen in that open set. -/
theorem IsLocalHomeomorph.exists_measurable_injective_lift
    {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] {π : X → Y} (hπ : IsLocalHomeomorph π)
    {U : Set X} (hU : IsOpen U) :
    ∃ S : Set X, MeasurableSet S ∧ S ⊆ U ∧ InjOn π S ∧ π '' S = π '' U := by
  classical
  obtain ⟨b, hb⟩ := exists_seq_basis (α := X)
  let V (i : ℕ) := if InjOn π (b i) ∧ b i ⊆ U then b i else ∅
  have ho i : IsOpen (V i) := by
    dsimp only [V]
    split_ifs with h
    · exact hb.isOpen (mem_range_self i)
    · exact isOpen_empty
  have hi i : InjOn π (V i) := by
    dsimp only [V]
    split_ifs with h
    · exact h.1
    · exact injOn_empty π
  have hsub i : V i ⊆ U := by
    dsimp only [V]
    split_ifs with h
    · exact h.2
    · exact empty_subset U
  have hcover (x : X) (hx : x ∈ U) : ∃ i, x ∈ V i := by
    obtain ⟨e, hxe, he⟩ := hπ x
    obtain ⟨s, ⟨i, rfl⟩, hxi, hs⟩ := hb.exists_subset_of_mem_open
      (show x ∈ U ∩ e.source from ⟨hx, hxe⟩) (hU.inter e.open_source)
    have hinj : InjOn π e.source := by rw [he]; exact e.injOn
    have hh : InjOn π (b i) ∧ b i ⊆ U :=
      ⟨hinj.mono (hs.trans inter_subset_right), hs.trans inter_subset_left⟩
    exact ⟨i, by simpa only [V, ite_eq_left hh] using hxi⟩
  let W (i : ℕ) := V i \ π ⁻¹' (⋃ j < i, π '' V j)
  let S := ⋃ i, W i
  have hm i : MeasurableSet (W i) := (ho i).measurableSet.diff
    (isOpen_iUnion (fun j => isOpen_iUnion (fun _ => hπ.isOpenMap _ (ho j)))
      |>.preimage hπ.continuous |>.measurableSet)
  have hsU : S ⊆ U := iUnion_subset (fun i => sdiff_subset.trans (hsub i))
  refine ⟨S, MeasurableSet.iUnion hm, hsU, ?_, Subset.antisymm (image_mono hsU) ?_⟩
  · rintro x hx y hy hxy
    obtain ⟨i, hi'⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj'⟩ := mem_iUnion.mp hy
    rcases lt_trichotomy i j with h | rfl | h
    · exact (hj'.2 (mem_iUnion₂.mpr ⟨i, h, x, hi'.1, hxy⟩)).elim
    · exact hi i hi'.1 hj'.1 hxy
    · exact (hi'.2 (mem_iUnion₂.mpr ⟨j, h, y, hj'.1, hxy.symm⟩)).elim
  · rintro _ ⟨x, hx, rfl⟩
    have hnon : ∃ i, π x ∈ π '' V i := by
      obtain ⟨i, hi'⟩ := hcover x hx
      exact ⟨i, x, hi', rfl⟩
    obtain ⟨z, hz, he⟩ := Nat.find_spec hnon
    refine ⟨z, mem_iUnion.mpr ⟨Nat.find hnon, hz, ?_⟩, he⟩
    intro hbad
    obtain ⟨j, hj, hmem⟩ := mem_iUnion₂.mp hbad
    exact Nat.find_min hnon hj (he ▸ hmem)
