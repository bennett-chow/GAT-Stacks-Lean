/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMetricModelOpenOverlapWithNativeSlice
import RicciFlow.VolumeDichotomy.ClosedRegularSliceActualKernelMeasure

/-! # The actual later-pole measure on a given metric model's native regular overlap -/

noncomputable section
open Set Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.CheegerGromovCompactness Bamler Bamler.MetricFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Topology Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] borelOf PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
private local instance {X : Type*} [TopologicalSpace X] (U : Opens X) :
    MeasurableSpace U := borel U
private local instance {X : Type*} [TopologicalSpace X] (U : Opens X) : BorelSpace U := ⟨rfl⟩

/-- Pull back the actual measure from an arbitrary later pole to the part of the
given metric chart over the native regular slice. Its density uses the same pole,
time and spatial embedding as the pulled-back measure. -/
theorem metric_model_ordinary_kernel_on_native_overlap
    {I : Set ℝ} (F : MetricFlow.{u} I) (ord : I.OrdConnected) (non : I.Nontrivial)
    (past : ∀ t ∈ I, ∃ s ∈ I, s < t) (t : I) {n : ℕ} (hn : 0 < n)
    [Nonempty (SliceManifold F t n)] (pole : F.SpaceTime) (before : (t : ℝ) < pole.time)
    (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 n)) (j : M.M → F.Slice t)
    (hj : Topology.IsOpenEmbedding j) (distances : ∀ p : M.M, ∃ B ∈ 𝓝 p,
      ∀ y ∈ B, ∀ z ∈ B, edist (j y) (j z) = riemannianEDistOf M.metric y z) :
    let e := SliceManifold.toSlice (F := F) (n := n) t.2
    let emb := SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := F) t.2 hn.ne'
    let U : Opens M.M := ⟨j ⁻¹' range e,emb.isOpen_range.preimage hj.continuous⟩
    letI : SigmaCompactSpace U :=
      isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen (𝓡 n) U.isOpen)
    let μ := F.kernel t pole.time before.le pole.point
    μ.comap (j ∘ (Subtype.val : U → M.M)) =
      (riemannianVolumeMeasure (𝓡 n) U (M.metric.restrictOpen U)).withDensity
        (fun x => ENNReal.ofReal (F.regularPartHeatKernel pole ⟨t,j x.val⟩)) := by
  intro e emb U
  dsimp only
  let μ := F.kernel t pole.time before.le pole.point
  let : SigmaCompactSpace U :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen (𝓡 n) U.isOpen)
  let : BorelSpace M.M := ⟨rfl⟩
  let : BorelSpace (SliceManifold F t n) := ⟨rfl⟩
  let : SigmaCompactSpace (SliceManifold F t n) := SliceManifold.sigmaCompactSpace ord non
  obtain ⟨k,hk,same,pull⟩ := metric_model_pullback_from_native_regular_slice F t hn
    M j hj distances
  let g := SliceManifold.metric F t n
  let v (x : SliceManifold F t n) :=
    ENNReal.ofReal (F.regularPartHeatKernel pole (x : F.regularPart))
  have inj : Injective k := by
    intro x y h
    exact Subtype.ext (hj.injective ((same x).symm.trans ((congrArg e h).trans (same y))))
  have openK : Topology.IsOpenEmbedding k :=
    .of_continuous_injective_isOpenMap hk.contMDiff.continuous inj hk.isOpenMap
  have mk := openK.measurableEmbedding
  have me := SliceManifold.measurableEmbedding_toSlice (F := F) (n := n) ord non t.2
  have original := (closedRegularSlice_actual_kernel_density ord non past pole t before n).2.2
  have maps : j ∘ (Subtype.val : U → M.M) = e ∘ k := (funext same).symm
  have atPoint (y : U) :
      v (k y) = ENNReal.ofReal (F.regularPartHeatKernel pole ⟨t,j y.val⟩) := by
    rw [← same,SliceManifold.mk_toSlice t.2 (k y)]
  rw [maps]
  ext A hA
  calc
    _ = μ ((e ∘ k) '' A) := (me.comp mk).comap_apply _ _
    _ = (μ.comap e) (k '' A) := by rw [Set.image_comp,me.comap_apply]
    _ = ∫⁻ x in k '' A, v x ∂riemannianVolumeMeasure (𝓡 n) _ g := by
      rw [original,withDensity_apply _ (mk.measurableSet_image' hA)]
    _ = ∫⁻ y in A, v (k y) ∂riemannianVolumeMeasure (𝓡 n) U (M.metric.restrictOpen U) := by
      apply setLIntegral_image_of_injective_local_isometry _ _ k hk inj
      intro y a b
      rw [← pull,localPullMetric_inner]
    _ = _ := by
      simp_rw [atPoint]
      exact (withDensity_apply _ hA).symm

end RicciFlow.VolumeDichotomy
