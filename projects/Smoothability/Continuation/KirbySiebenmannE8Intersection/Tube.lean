import Continuation.KirbySiebenmannE8Intersection.PortBase

/-! An actual open tubular neighborhood of each complete core inside the plumbed quotient. -/
noncomputable section
open Set Topology Metric
namespace Smoothability.EightPlumbing
open Kummer TauCeti

/-- The open unit disk subbundle of the actual O(−2) resolution, using the blowdown sup norm. -/
def openDiskBundle : TopologicalSpace.Opens Resolution :=
  ⟨{x | ‖(resolutionMap x).val‖ < 1},
    isOpen_lt ((continuous_subtype_val.comp resolutionMap.continuous).norm) continuous_const⟩

private theorem openDiskBundle_subset : (openDiskBundle : Set Resolution) ⊆ diskSet := by
  intro x hx
  have hn : ‖(resolutionMap x).val‖ ≤ 1 := le_of_lt hx
  rcases exists_resolution_chart_norm_le_one x with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · left
    rw [resolutionMap_left] at hn
    exact ⟨z, ⟨mem_closedBall_zero_iff.mpr ((norm_fst_le (resolutionMapLeft z).val).trans hn),
      mem_closedBall_zero_iff.mpr hz⟩, rfl⟩
  · right
    rw [resolutionMap_right] at hn
    exact ⟨z, ⟨mem_closedBall_zero_iff.mpr (((norm_snd_le (resolutionMapRight z).val.2).trans
      (norm_snd_le (resolutionMapRight z).val)).trans hn), mem_closedBall_zero_iff.mpr hz⟩, rfl⟩

private def tubeToBlock : C(openDiskBundle, DiskBundle) :=
  ⟨Set.inclusion openDiskBundle_subset, continuous_inclusion _⟩

/-- Include the full open normal disk bundle of vertex i in the original plumbed quotient. -/
def tube (i : Fin 8) : C(openDiskBundle, Plumbing) := (block i).comp tubeToBlock

private theorem base_window (i : Fin 8) (z : UnitDisk × UnitDisk) :
    resolutionBase (window i z).val = projectiveLineLeft (baseCoord i z.1.val) :=
  resolutionBase_left (z.2.val, baseCoord i z.1.val)

private theorem block_mem_tube (i k : Fin 8) (x : DiskBundle) :
    block k x ∈ range (tube i) ↔ (k = i ∧ x.val ∈ openDiskBundle) ∨
      (e8Plumbing.toSimpleGraph.Adj i k ∧ resolutionBase x.val ∈ portBase i) := by
  constructor
  · rintro ⟨p, hp⟩
    by_cases hk : i = k
    · subst k
      have he : p.val = x.val :=
        congrArg (fun z : DiskBundle => z.val) (block_injective i hp)
      exact Or.inl ⟨rfl, he ▸ p.property⟩
    · obtain ⟨ha, z, hpz, hx⟩ := (block_eq_iff hk _ _).mp hp
      have hv : ‖(z.2 : ℂ)‖ < 1 := by
        rw [← norm_resolutionMap_window k z, ← hpz]
        exact p.property
      refine Or.inr ⟨ha, ⟨z.2.val, mem_ball_zero_iff.mpr hv⟩, ?_⟩
      exact (base_window i z.swap).symm.trans
        (congrArg (fun y : DiskBundle => resolutionBase y.val) hx.symm)
  · rintro (⟨rfl, hx⟩ | ⟨ha, u, hu⟩)
    · exact ⟨⟨x.val, hx⟩, rfl⟩
    · let w : UnitDisk := ⟨u.val, ball_subset_closedBall u.property⟩
      obtain ⟨v, hx⟩ := exists_window_of_base (x := x) (i := i) (u := w) hu.symm
      have hmem : (window k (v, w)).val ∈ openDiskBundle := by
        change ‖(resolutionMap (window k (v, w)).val).val‖ < 1
        rw [norm_resolutionMap_window]
        exact mem_ball_zero_iff.mp u.property
      refine ⟨⟨(window k (v, w)).val, hmem⟩, (block_eq_iff ha.ne _ _).mpr ?_⟩
      exact ⟨ha, (v, w), rfl, hx⟩

/-- The embedded tubular neighborhood is open in the whole plumbed quotient. -/
theorem isOpenEmbedding_tube (i : Fin 8) : IsOpenEmbedding (tube i) := by
  refine ⟨(isClosedEmbedding_block i).isEmbedding.comp (IsEmbedding.subtypeVal.codRestrict _ _), ?_⟩
  let q := Quotient.mk plumbingSetoid
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  apply hq.isCoinducing.isOpen_preimage.mp
  let V : Set DiskBundle := (Subtype.val : DiskBundle → Resolution) ⁻¹' (openDiskBundle : Set _)
  let W : Set DiskBundle := (fun x : DiskBundle => resolutionBase x.val) ⁻¹' portBase i
  have he : q ⁻¹' range (tube i) = ({i} ×ˢ V) ∪ ({k | e8Plumbing.toSimpleGraph.Adj i k} ×ˢ W) := by
    ext ⟨k, x⟩
    exact block_mem_tube i k x
  rw [he]
  exact ((isOpen_discrete _).prod (openDiskBundle.isOpen.preimage continuous_subtype_val)).union
    ((isOpen_discrete _).prod ((isOpen_portBase i).preimage
      (resolutionBase.continuous.comp continuous_subtype_val)))

/-- The open tubular neighborhood contains every point of the original embedded projective line. -/
theorem range_core_subset_tube (i : Fin 8) : range (core i) ⊆ range (tube i) := by
  rintro _ ⟨p, rfl⟩
  have he : resolutionMap (resolutionZeroSection p) = coneVertex :=
    (exceptionalProjectiveLineHomeomorph.symm p).property
  have hm : resolutionZeroSection p ∈ openDiskBundle := by
    change ‖(resolutionMap (resolutionZeroSection p)).val‖ < 1
    rw [he]
    change ‖(0 : ℂ × ℂ × ℂ)‖ < 1
    simp
  exact ⟨⟨resolutionZeroSection p, hm⟩, rfl⟩

end Smoothability.EightPlumbing
