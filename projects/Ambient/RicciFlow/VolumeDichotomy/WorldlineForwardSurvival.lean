/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineForwardClosed
import Mathlib.Topology.Sequences

/-! # Actual forward worldline continuation from complete nonnegative-Ricci slices

This theorem proves forward continuation only. It does not assume or infer
backwards completeness, bounded slice curvature, or an ordinary global flow.
An ambient interval extending to positive time makes zero an interior slice.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I)
  (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- Every actual worldline survives from one interior time to any later interior
time when the actual slices are complete and connected with nonnegative Ricci. -/
theorem worldline_survives_forward_of_complete_connected_nonneg_ricci
    {a b : ℝ} (n : ℕ) [NeZero n] (x : SliceManifold F a n)
    (ha : a ∈ interior I) (hb : b ∈ interior I) (hab : a ≤ b)
    (hconnected : ∀ s ∈ interior I, ConnectedSpace (SliceManifold F s n))
    (hcomplete : ∀ s ∈ interior I, CompleteWorldlineSlice F hI hIn s n)
    (hRic : ∀ s ∈ I, ∀ y : SliceManifold F s n, ∀ w : TangentSpace (𝓡 n) y,
      0 ≤ ricciTensor (SliceManifold.metric F s n) y w w) :
    b ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (x : F.regularPart) := by
  let S := F.regularPartSpacetime hI hIn hcompat
  let P := S.survivalTimes (x : F.regularPart)
  have hInt : (interior I).OrdConnected :=
    (show Convex ℝ I from hI.convex).interior.ordConnected
  have hwindow : Icc a b ⊆ interior I := hInt.out ha hb
  have hclosed : IsClosed (P ∩ Icc a b) := by
    apply IsSeqClosed.isClosed
    intro u c hu hc
    have hcc : c ∈ Icc a b := isClosed_Icc.mem_of_tendsto hc
      (Filter.Eventually.of_forall (fun j => (hu j).2))
    exact ⟨worldline_mem_survivalTimes_of_forward_sequence F hI hIn hcompat n x
      hcc.1 (hwindow hcc) hconnected hcomplete hRic u (fun j => (hu j).1) hc,hcc⟩
  have haP : a ∈ P := by
    simpa only [show S.time (x : F.regularPart) = a from x.time_val] using
      S.time_mem_survivalTimes (x : F.regularPart)
  have hsub := hclosed.Icc_subset_of_forall_mem_nhdsWithin haP (by
    rintro s ⟨hsP,hs⟩
    have hsn := worldline_survivalTimes_mem_nhdsWithin S (x : F.regularPart) hsP
    rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp
      (hwindow (Ico_subset_Icc_self hs)))] at hsn
    exact mem_nhdsWithin_of_mem_nhds hsn)
  exact hsub (right_mem_Icc.mpr hab)

end RicciFlow.VolumeDichotomy
