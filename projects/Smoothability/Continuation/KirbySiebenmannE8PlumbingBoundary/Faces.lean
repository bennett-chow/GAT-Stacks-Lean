import Continuation.KirbySiebenmannE8PlumbingBoundary.Norm

/-! The exposed compact faces after all seven bidisk identifications. -/
noncomputable section
open Set Topology Metric
namespace Smoothability.EightPlumbing
open Kummer TauCeti

/-- The union of the honest open disk-bundle charts in the compact plumbing. -/
def openTubeUnion : TopologicalSpace.Opens Plumbing :=
  ⨆ i : Fin 8, ⟨range (tube i), (isOpenEmbedding_tube i).isOpen_range⟩

/-- The complementary closed locus of exposed faces, including their seams. -/
def exposedFaces : Set Plumbing := (openTubeUnion : Set Plumbing)ᶜ

theorem isCompact_exposedFaces : IsCompact exposedFaces :=
  openTubeUnion.isOpen.isClosed_compl.isCompact

private theorem same_tube (i : Fin 8) (x : DiskBundle) :
    block i x ∈ range (tube i) ↔ ‖(resolutionMap x.val).val‖ < 1 := by
  constructor
  · rintro ⟨w, hw⟩
    have h : w.val = x.val := congrArg (fun t : DiskBundle => t.val) (block_injective i hw)
    exact h ▸ w.property
  · intro h
    exact ⟨⟨x.val, h⟩, rfl⟩

private theorem other_tube {i j : Fin 8} (hij : i ≠ j) (x : DiskBundle) :
    block i x ∈ range (tube j) ↔
      e8Plumbing.toSimpleGraph.Adj i j ∧ resolutionBase x.val ∈ portBase j := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨ha, z, hx, hpz⟩ := (block_eq_iff hij _ _).mp hp.symm
    have hn : ‖(z.1 : ℂ)‖ < 1 := by
      rw [← show ‖(resolutionMap (window i z.swap).val).val‖ = ‖(z.1 : ℂ)‖ from
        norm_resolutionMap_window i z.swap, ← hpz]
      exact p.property
    refine ⟨ha, ⟨z.1.val, mem_ball_zero_iff.mpr hn⟩, ?_⟩
    have he : resolutionBase (window j z).val = projectiveLineLeft (baseCoord j z.1.val) :=
      resolutionBase_left (z.2.val, baseCoord j z.1.val)
    exact he.symm.trans (congrArg (fun y : DiskBundle => resolutionBase y.val) hx.symm)
  · rintro ⟨ha, u, hu⟩
    let a : UnitDisk := ⟨u.val, ball_subset_closedBall u.property⟩
    obtain ⟨b, hb⟩ := exists_window_of_base (x := x) (i := j) (u := a) hu.symm
    have hm : (window i (b, a)).val ∈ openDiskBundle := by
      change ‖(resolutionMap (window i (b, a)).val).val‖ < 1
      rw [norm_resolutionMap_window]
      exact mem_ball_zero_iff.mp u.property
    exact ⟨⟨(window i (b, a)).val, hm⟩,
      ((block_eq_iff hij _ _).mpr ⟨ha, (a, b), hb, rfl⟩).symm⟩

/-- In the actual i-th compact vertex block, the external face is precisely the unit
fiber circle over the complement of the interiors of all incident plumbing base disks. -/
theorem block_mem_exposedFaces (i : Fin 8) (x : DiskBundle) :
    block i x ∈ exposedFaces ↔ ‖(resolutionMap x.val).val‖ = 1 ∧
      ∀ j, e8Plumbing.toSimpleGraph.Adj i j → resolutionBase x.val ∉ portBase j := by
  have h : block i x ∈ openTubeUnion ↔ ∃ j, block i x ∈ range (tube j) := by simp [openTubeUnion]
  change block i x ∉ (openTubeUnion : Set Plumbing) ↔ _
  constructor
  · intro hn
    have hs : ¬‖(resolutionMap x.val).val‖ < 1 :=
      fun hlt => hn (h.mpr ⟨i, (same_tube i x).mpr hlt⟩)
    refine ⟨le_antisymm ((mem_diskSet_iff_blowdown _).mp x.property) (le_of_not_gt hs), ?_⟩
    intro j ha hx
    exact hn (h.mpr ⟨j, (other_tube ha.ne x).mpr ⟨ha, hx⟩⟩)
  · rintro ⟨hn, he⟩ hm
    obtain ⟨j, hj⟩ := h.mp hm
    by_cases hij : i = j
    · subst j
      exact (lt_irrefl (1 : ℝ)) (hn ▸ (same_tube i x).mp hj)
    · obtain ⟨ha, hx⟩ := (other_tube hij x).mp hj
      exact he j ha hx

end Smoothability.EightPlumbing
