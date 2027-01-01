/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMetricModelOpenOverlapWithNativeSlice
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
import DifferentialGeometry.Geometry.Metric.PullbackScaling
import DifferentialGeometry.Topology.Manifold.OpenCoverLocalDiffeomorph

/-! # The moving metric-model chart on the original regular fibers -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness Bamler Bamler.MetricFlow
open scoped Topology Manifold ContDiff ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Pull a metric model back through the actual reference slice embedding. Following
the regular homothety from that reference gives a local diffeomorphism into the
target native slice with the age-scaled model metric. Both maps have the same domain. -/
theorem metric_model_overlap_along_regular_fiber_homothety
    {I : Set ℝ} (F : MetricFlow.{u} I) (s t : I) {n : ℕ} (hn : 0 < n)
    [Nonempty (SliceManifold F s n)] [SigmaCompactSpace (SliceManifold F s n)]
    (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 n)) (j : M.M → F.Slice s)
    (hj : Topology.IsOpenEmbedding j)
    (distances : ∀ p : M.M, ∃ W ∈ 𝓝 p, ∀ x ∈ W, ∀ y ∈ W,
      edist (j x) (j y) = riemannianEDistOf M.metric x y)
    (V : Opens (SliceManifold F s n)) (whole : V = ⊤) (V' : Opens (SliceManifold F t n))
    (D : V ≃ₘ⟮𝓡 n, 𝓡 n⟯ V') (a : ℝ) (ha : 0 < a)
    (scale : Diffeomorph.pullbackMetricCross ((SliceManifold.metric F t n).restrictOpen V') D =
      scaleMetric a ha ((SliceManifold.metric F s n).restrictOpen V)) :
    let e := SliceManifold.toSlice (F := F) (n := n) s.2
    let emb := SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := F) s.2 hn.ne'
    let U : Opens M.M := ⟨j ⁻¹' range e,emb.isOpen_range.preimage hj.continuous⟩
    ∃ (l : U → V) (_ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ l),
      (∀ x, e (l x).val = j x.val) ∧
        ∃ hd : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (fun x => (D (l x)).val),
          localPullMetric (SliceManifold.metric F t n) (fun x => (D (l x)).val) hd =
            scaleMetric a ha (M.metric.restrictOpen U) := by
  intro e emb U
  obtain ⟨k,hk,agree,metric⟩ := metric_model_pullback_from_native_regular_slice F s hn M j
    hj distances
  let l (x : U) : V := ⟨k x,whole.symm ▸ mem_univ _⟩
  have hl : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ l := fun x =>
    isLocalDiffeomorphAt_of_comp_right (hk.contMDiff.continuous.subtype_mk _).continuousAt
      (isLocalDiffeomorph_subtype_val (I := 𝓡 n) V (l x)) (hk x)
  let hD := D.isLocalDiffeomorph
  let hd := isLocalDiffeomorph_comp hD hl
  let hinc := isLocalDiffeomorph_subtype_val (I := 𝓡 n) V'
  let dst := isLocalDiffeomorph_comp hinc hd
  refine ⟨l,hl,agree,dst,?_⟩
  have source : localPullMetric ((SliceManifold.metric F s n).restrictOpen V) l hl =
      M.metric.restrictOpen U := by
    rw [← localPullMetric_subtype_val,localPullMetric_comp _ _ _
      (isLocalDiffeomorph_subtype_val V) hl hk]
    exact metric
  change localPullMetric _ (Subtype.val ∘ (D ∘ l)) dst = _
  rw [← localPullMetric_comp _ _ _ hinc hd dst,localPullMetric_subtype_val,
    ← localPullMetric_comp _ _ _ hD hl hd,← Diffeomorph.pullbackMetricCross_eq_localPullMetric,
    scale,localPullMetric_scaleMetric,source]

end RicciFlow.VolumeDichotomy
