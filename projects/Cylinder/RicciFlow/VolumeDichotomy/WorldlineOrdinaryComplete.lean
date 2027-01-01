/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineOrdinaryRecovery
import RicciFlow.VolumeDichotomy.WorldlineGlobalCompleteness

/-! # Complete ordinary Ricci flow reconstructed from genuine slice bounds -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I)
  (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- Actual slice bounds and native scalar time control reconstruct a genuine
complete ordinary Ricci flow and its actual spacetime product identification. -/
theorem worldline_exists_complete_ordinary_flow_of_slice_scalar_bounds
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
    (htime : ForwardFlowBoxScalarControl F hI hIn hcompat n C)
    {t : ℝ} (ht : t ∈ I) :
    let A : TopologicalSpace.Opens (SliceManifold F t n) := ⊤
    let S := F.regularPartSpacetime hI hIn hcompat
    ∃ e : (A × I) ≃ₜ F.regularPart,
      (∀ p, e p = S.survivalPoint ((p.1 : SliceManifold F t n) : F.regularPart) p.2) ∧
      IsRicciFlowOn (SliceManifold.flowBoxMetric hI hIn hcompat A) I ∧
      ∀ r ∈ I, CompleteWorldlineFlowBox F hI hIn hcompat t n r := by
  intro A S
  have hglobal := worldline_global_survival_of_slice_scalar_bounds F hI hIn hcompat
    hopen n hC hcover hconnected hcomplete hRic hS hcone hslice htime
  obtain ⟨e,he,hflow⟩ := worldline_exists_ordinary_flow_product F hI hIn hcompat ht n
    hcover hglobal
  exact ⟨e,he,hflow,worldline_full_flowBox_complete_of_global_survival F hI hIn hcompat
    ht n hglobal (fun r hr => hcomplete r
      (mem_interior_iff_mem_nhds.mpr (hopen.mem_nhds hr)))⟩

end RicciFlow.VolumeDichotomy
