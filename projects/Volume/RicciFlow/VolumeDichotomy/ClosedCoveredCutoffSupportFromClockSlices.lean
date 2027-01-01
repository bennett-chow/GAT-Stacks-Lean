/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCompactClosureFromNativeClockSlices
import RicciFlow.VolumeDichotomy.ClosedCoveredRegularSpacetime

/-! # Compact support on the actual covered regular spacetime -/
noncomputable section
open Set Filter TopologicalSpace Function RicciFlow.Geometry Bamler Bamler.MetricFlow
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Compactness of the fixed-slice clock footpoints gives compact support on the
specified covered smooth spacetime. The compact closure remains inside that cover. -/
theorem covered_cutoff_hasCompactSupport_of_fixed_slice_clock_paths
    {I : Set ℝ} {F : MetricFlow I} (ord : I.OrdConnected) (nontriv : I.Nontrivial)
    (compat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (A : Set F.RegularChart) (n : ℕ) (η : CoveredRegularSpacetime F A n → ℝ)
    (B : Set ℝ) (compact : IsCompact B) (band : B ⊆ interior I) :
    let M := F.regularPartSpacetime ord nontriv compat
    let e := (CoveredRegularSpacetime.nativePoint : CoveredRegularSpacetime F A n → F.regularPart)
    (∀ x, η x ≠ 0 → M.time (e x) ∈ B) →
    (∀ t ∈ B, ∃ δ > 0, ∃ K : Set (M.slice t), IsCompact K ∧
      (∀ y ∈ K, (y : F.regularPart) ∈ range e) ∧ ∀ x, η x ≠ 0 →
        |M.time (e x) - t| < δ → ∃ y ∈ K, M.SurvivesTo y.val (M.time (e x)) (e x)) →
    HasCompactSupport η := by
  intro M e times footpoints
  let T := e '' support η
  have embedding : Topology.IsOpenEmbedding e := CoveredRegularSpacetime.isOpenEmbedding_nativePoint
  obtain ⟨compactT,retain⟩ := compact_closure_inside_open_of_fixed_slice_clock_paths M
    (range e) embedding.isOpen_range B compact band T
    (by rintro _ ⟨x,hx,rfl⟩; exact times x hx) (by
      intro t ht
      obtain ⟨δ,dp,K,comp,inside,lift⟩ := footpoints t ht
      refine ⟨δ,dp,K,comp,inside,?_⟩
      rintro _ ⟨x,hx,rfl⟩ near
      exact lift x hx near)
  have compactPre := embedding.isEmbedding.isInducing.isCompact_preimage' compactT retain
  apply compactPre.of_isClosed_subset isClosed_closure
  exact closure_minimal (fun x hx => subset_closure (mem_image_of_mem e hx))
    (isClosed_closure.preimage embedding.continuous)

end RicciFlow.VolumeDichotomy
