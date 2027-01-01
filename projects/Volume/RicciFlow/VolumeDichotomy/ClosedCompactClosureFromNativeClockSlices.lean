/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCompactTubeOnNativeClock

/-! # Spacetime compactness inside a prescribed regular open set -/
noncomputable section
open Set Filter RicciFlow.Geometry
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- If the short clock paths of a localized set can be traced back to compact sets in
fixed slices, its entire spacetime closure is compact and stays inside the specified
open regular locus. The compact slices and their neighborhoods may vary with time. -/
theorem compact_closure_inside_open_of_fixed_slice_clock_paths {I : Set ℝ} {X : Type*}
    [TopologicalSpace X] [T2Space X] (M : RicciFlowSpacetime I X)
    (V : Set X) (op : IsOpen V) (B : Set ℝ) (timeCompact : IsCompact B)
    (band : B ⊆ interior I) (S : Set X) (times : ∀ z ∈ S, M.time z ∈ B)
    (back : ∀ t ∈ B, ∃ δ > 0, ∃ K : Set (M.slice t), IsCompact K ∧
      (∀ y ∈ K, (y : X) ∈ V) ∧ ∀ z ∈ S, |M.time z - t| < δ →
        ∃ y ∈ K, M.SurvivesTo y.val (M.time z) z) :
    IsCompact (closure S) ∧ closure S ⊆ V := by
  classical
  choose δ dp K compactK inside lift using fun t : B => back t.val t.property
  choose ε ep C compactC inV tube using fun t : B =>
    compact_native_clock_tube_inside_open M (band t.property) (K t) (compactK t)
      V op (inside t)
  let radius (t : B) := min (δ t) (ε t)
  have positive (t : B) : 0 < radius t := lt_min (dp t) (ep t)
  let U (t : B) := Ioo ((t : ℝ) - radius t) ((t : ℝ) + radius t)
  have cover : B ⊆ ⋃ t : B, U t := by
    intro t ht
    exact mem_iUnion.mpr ⟨⟨t,ht⟩,by linarith [positive ⟨t,ht⟩],
      by linarith [positive ⟨t,ht⟩]⟩
  obtain ⟨F,finiteCover⟩ := timeCompact.elim_finite_subcover U (fun _ => isOpen_Ioo) cover
  let H := ⋃ t ∈ F, C t
  have compactH : IsCompact H := F.isCompact_biUnion fun t _ => compactC t
  have contains : S ⊆ H := by
    intro z hz
    obtain ⟨t,ht⟩ := mem_iUnion.mp (finiteCover (times z hz))
    obtain ⟨member,window⟩ := mem_iUnion.mp ht
    have close : |M.time z - (t : ℝ)| < radius t :=
      abs_lt.mpr ⟨by linarith [window.1],by linarith [window.2]⟩
    obtain ⟨y,hy,path⟩ := lift t z hz (close.trans_le (min_le_left _ _))
    have endpoint := (tube t y hy (M.time z) (close.le.trans (min_le_right _ _))).2
    exact mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨member,path.survivalPoint_eq ▸ endpoint⟩⟩
  have retain := closure_minimal contains compactH.isClosed
  refine ⟨compactH.of_isClosed_subset isClosed_closure retain,retain.trans ?_⟩
  exact iUnion_subset fun t => iUnion_subset fun _ => inV t

end RicciFlow.VolumeDichotomy
