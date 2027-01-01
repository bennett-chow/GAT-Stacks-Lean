/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineBackwardSurvival
import RicciFlow.VolumeDichotomy.WorldlineOrdinaryFlow

/-! # Global ordinary recovery from actual slice bounds

The only analytic time-control contract concerns the actual native full forward
flow-box scalar. It does not assume backwards survival or an ordinary global
model. The rank-one surface argument supplies the separate slice scalar bounds.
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

/-- Genuine scalar time regularity and the scalar differential inequality on the
actual full forward flow boxes. The common coefficient is uniform in the slice. -/
structure ForwardFlowBoxScalarControl (n : ℕ) (C : ℝ) : Prop where
  continuous : ∀ a b, a ∈ interior I → b ∈ interior I → a ≤ b →
    ∀ z : (⊤ : TopologicalSpace.Opens (SliceManifold F a n)), ContinuousOn
      (fun s => metricScalarAt
        (SliceManifold.flowBoxMetric hI hIn hcompat ⊤ s) z) (Icc a b)
  derivative : ∀ a b, a ∈ interior I → b ∈ interior I → a ≤ b →
    ∀ z : (⊤ : TopologicalSpace.Opens (SliceManifold F a n)), ∀ s ∈ Ioo a b,
      DifferentiableAt ℝ
        (fun r => metricScalarAt (SliceManifold.flowBoxMetric hI hIn hcompat ⊤ r) z) s ∧
      |deriv (fun r => metricScalarAt
        (SliceManifold.flowBoxMetric hI hIn hcompat ⊤ r) z) s| ≤
        C * metricScalarAt (SliceManifold.flowBoxMetric hI hIn hcompat ⊤ s) z ^ 2

/-- Actual global worldlines are derived from complete connected slices,
nonnegative Ricci, slice scalar bounds and native scalar time control. -/
theorem worldline_global_survival_of_slice_scalar_bounds
    (hopen : IsOpen I) (n : ℕ) [NeZero n] {C : ℝ} (hC : 0 ≤ C)
    (hcover : ∀ z : F.regularPart, ∃ φ : F.RegularChart,
      φ.dim = n ∧ z ∈ range φ.toRegularPartChart)
    (hconnected : ∀ s ∈ interior I, ConnectedSpace (SliceManifold F s n))
    (hcomplete : ∀ s ∈ interior I, CompleteWorldlineSlice F hI hIn s n)
    (hRic : ∀ s ∈ I, ∀ y : SliceManifold F s n, ∀ w : TangentSpace (𝓡 n) y,
      0 ≤ ricciTensor (SliceManifold.metric F s n) y w w)
    (hS : ∀ s ∈ I, ∀ y : SliceManifold F s n,
      0 ≤ metricScalarAt (SliceManifold.metric F s n) y)
    (hcone : ∀ s ∈ I, ∀ y : SliceManifold F s n, ∀ w : TangentSpace (𝓡 n) y,
      |ricciTensor (SliceManifold.metric F s n) y w w| ≤
        metricScalarAt (SliceManifold.metric F s n) y *
          (SliceManifold.metric F s n).inner y w w)
    (hslice : ∀ s ∈ I, ∃ K : ℝ, ∀ y : SliceManifold F s n,
      metricScalarAt (SliceManifold.metric F s n) y ≤ K)
    (htime : ForwardFlowBoxScalarControl F hI hIn hcompat n C) :
    ∀ z : F.regularPart, I ⊆
      (F.regularPartSpacetime hI hIn hcompat).survivalTimes z := by
  intro z r hr
  let S := F.regularPartSpacetime hI hIn hcompat
  let b := S.time z
  have hb : b ∈ I := S.time_mem z
  have hbi : b ∈ interior I := mem_interior_iff_mem_nhds.mpr (hopen.mem_nhds hb)
  have hri : r ∈ interior I := mem_interior_iff_mem_nhds.mpr (hopen.mem_nhds hr)
  obtain ⟨φ,hφdim,hφz⟩ := hcover z
  let y : SliceManifold F b n := ⟨z,rfl,φ,hφdim,hφz⟩
  rcases le_total b r with hbr | hrb
  · exact worldline_survives_forward_of_complete_connected_nonneg_ricci F hI hIn hcompat
      n y hbi hri hbr hconnected hcomplete hRic
  · have hwindow : Icc r b ⊆ I := hI.out hr hb
    exact worldline_survives_backward_of_slice_scalar_bounds F hI hIn hcompat n
      hri hbi hrb hC hconnected hcomplete hRic
      (fun s hs => hS s (hwindow hs)) (fun s hs => hcone s (hwindow hs))
      (fun s hs => hslice s (hwindow hs))
      (htime.continuous r b hri hbi hrb) (htime.derivative r b hri hbi hrb) y

end RicciFlow.VolumeDichotomy
