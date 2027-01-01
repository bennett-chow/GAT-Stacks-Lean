/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMetricModelAlongRegularFiberHomotheties
import RicciFlow.VolumeDichotomy.ClosedNativeHeatChartOnTheAmbientMetricModel

/-! # The whole native overlap of a prescribed coherent metric action -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness Bamler Bamler.MetricFlow
open scoped Topology Manifold ContDiff ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The actual reference embedding and the prescribed regular homothety determine
one open subset of the original metric model for the entire native-chart overlap.
The source and target slice points and the physical metric factor are retained. -/
theorem actual_moving_native_metric_overlap
    {I : Set ℝ} (F : MetricFlow.{u} I) (s t : I) {n : ℕ} (hn : 0 < n)
    [Nonempty (SliceManifold F s n)] [SigmaCompactSpace (SliceManifold F s n)]
    (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 n)) (j : M.M → F.Slice s)
    (hj : Topology.IsOpenEmbedding j)
    (distances : ∀ p : M.M, ∃ B ∈ 𝓝 p, ∀ x ∈ B, ∀ y ∈ B,
      edist (j x) (j y) = riemannianEDistOf M.metric x y)
    (V : Opens (SliceManifold F s n)) (whole : V = ⊤)
    (V' : Opens (SliceManifold F t n)) (D : V ≃ₘ⟮𝓡 n, 𝓡 n⟯ V')
    (a : ℝ) (ha : 0 < a)
    (scale : Diffeomorph.pullbackMetricCross ((SliceManifold.metric F t n).restrictOpen V') D =
      scaleMetric a ha ((SliceManifold.metric F s n).restrictOpen V))
    (φ : F.RegularChart) (ht : (t : ℝ) ∈ φ.openTimes) (dim : φ.dim = n) :
    let emb := SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := F) s.2 hn.ne'
    let U : Opens M.M := ⟨j ⁻¹' range (SliceManifold.toSlice (F := F) (n := n) s.2),
      emb.isOpen_range.preimage hj.continuous⟩
    ∃ (source : U → V) (_ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ source)
      (O : Opens M.M) (sub : (O : Set M.M) ⊆ U) (k : O → φ.Carrier)
      (hk : IsLocalDiffeomorph (𝓡 n) (𝓡 φ.dim) ∞ k),
      (∀ y : U, SliceManifold.toSlice s.2 (source y).val = j y.val) ∧
      (∀ y : U, y.val ∈ O ↔ (D (source y)).val ∈ range (φ.toSliceManifold ht dim)) ∧
      (∀ y : O, φ.toSliceManifold ht dim (k y) =
        (D (source ⟨y.val,sub y.property⟩)).val) ∧
      localPullMetric (φ.metric t) k hk = scaleMetric a ha (M.metric.restrictOpen O) := by
  intro emb U
  obtain ⟨source,hs,initial,hd,pull⟩ := metric_model_overlap_along_regular_fiber_homothety
    F s t hn M j hj distances V whole V' D a ha scale
  obtain ⟨O,sub,k,hk,mem,hit,metric⟩ := prescribed_native_heat_chart_on_ambient_metric_model
    φ ht dim M.metric U a ha (fun y => (D (source y)).val) hd pull
  exact ⟨source,hs,O,sub,k,hk,initial,mem,hit,metric⟩

end RicciFlow.VolumeDichotomy
