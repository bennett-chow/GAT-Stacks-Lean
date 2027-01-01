/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MetricRegularModelChartOverlap
import RicciFlow.Bamler.MetricFlow.SliceMetricDistance
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityPullback
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-! # The metric model pulled back from the native regular time slice -/

noncomputable section

open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow RicciFlow.Geometry
open scoped Topology Manifold ContDiff ENNReal

namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- On the whole open preimage of the native regular slice, the inverse slice embedding
takes the chosen metric model smoothly into the native manifold and pulls the native
metric back to the restriction of the original model metric. -/
theorem metric_model_pullback_from_native_regular_slice
    {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) {n : ℕ} (hn : 0 < n)
    [Nonempty (SliceManifold F t n)] [SigmaCompactSpace (SliceManifold F t n)]
    (P : PointedRiemannianManifold.{u, 0, 0} (𝓡 n)) (j : P.M → F.Slice t)
    (hj : Topology.IsOpenEmbedding j)
    (distances : ∀ p : P.M, ∃ W ∈ 𝓝 p, ∀ a ∈ W, ∀ b ∈ W,
      edist (j a) (j b) = riemannianEDistOf P.metric a b) :
    let e := SliceManifold.toSlice (F := F) (n := n) t.2
    let emb := SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := F) t.2 hn.ne'
    let U : Opens P.M := ⟨j ⁻¹' range e,emb.isOpen_range.preimage hj.continuous⟩
    ∃ (k : U → SliceManifold F t n) (hk : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ k),
      (∀ y, e (k y) = j y.val) ∧
        localPullMetric (SliceManifold.metric F t n) k hk = P.metric.restrictOpen U := by
  intro e emb U
  let H := emb.toOpenPartialHomeomorph e
  let K := H.symm ∘ j
  have target : H.target = range e := emb.toOpenPartialHomeomorph_target e
  have back (z : P.M) (hz : z ∈ U) : e (K z) = j z :=
    H.right_inv (target.symm ▸ (show j z ∈ range e from hz))
  have localEq (y : P.M) (hy : y ∈ U) : ∃ V ∈ 𝓝 y, ∀ a ∈ V, ∀ b ∈ V,
      riemannianEDistOf (SliceManifold.metric F t n) (K a) (K b) =
        riemannianEDistOf P.metric a b := by
    have src : j y ∈ H.symm.source := by
      change j y ∈ H.target
      exact target.symm ▸ (show j y ∈ range e from hy)
    have kc : ContinuousAt K y := (H.symm.continuousAt src).comp hj.continuous.continuousAt
    obtain ⟨V,hV,model⟩ := distances y
    obtain ⟨D,hD,native⟩ := SliceManifold.exists_mem_nhds_edist_toSlice_eq t.2 (K y)
    refine ⟨(U : Set P.M) ∩ V ∩ K ⁻¹' D, inter_mem (inter_mem (U.isOpen.mem_nhds hy) hV)
      (kc hD),?_⟩
    intro a ha b hb
    rw [← native _ ha.2 _ hb.2]
    exact (congrArg₂ edist (back a ha.1.1) (back b hb.1.1)).trans (model a ha.1.2 b hb.1.2)
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by
    rw [finrank_euclideanSpace_fin]
    exact hn.ne'⟩
  have hK := isLocalDiffeomorphOn_of_locally_riemannianEDistOf_eq P.metric
    (SliceManifold.metric F t n) rfl U.isOpen localEq
  let k := fun y : U => K y.val
  have hk : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ k := isLocalDiffeomorph_restrict_open U hK
  refine ⟨k,hk,fun y => back _ y.2,?_⟩
  apply SmoothRiemannianMetric.ext_inner
  intro y v w
  rw [localPullMetric_inner]
  dsimp only [k]
  rw [DifferentialGeometry.mfderiv_restrict_open]
  exact (contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq
    P.metric (SliceManifold.metric F t n) localEq).2 y.val y.2 v w

end RicciFlow.VolumeDichotomy
