/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineForwardSurvival
import RicciFlow.VolumeDichotomy.WorldlineScalarCompleteImage
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! # Backwards worldlines from slice bounds on an actual forward flow box

Forward survival is proved from complete nonnegative-Ricci slices. Slice-wise
scalar bounds and the genuine scalar ODE then make its transported full image
complete and surjective. The scalar continuity and ODE below refer to that
actual native flow-box metric, not an assumed ordinary global model.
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

/-- Slice-wise scalar bounds and actual scalar ODE control upgrade the proved
forward continuation to backwards survival between two interior times. -/
theorem worldline_survives_backward_of_slice_scalar_bounds
    {a b C : ℝ} (n : ℕ) [NeZero n] (ha : a ∈ interior I) (hb : b ∈ interior I)
    (hab : a ≤ b) (hC : 0 ≤ C)
    (hconnected : ∀ s ∈ interior I, ConnectedSpace (SliceManifold F s n))
    (hcomplete : ∀ s ∈ interior I, CompleteWorldlineSlice F hI hIn s n)
    (hRic : ∀ s ∈ I, ∀ y : SliceManifold F s n, ∀ w : TangentSpace (𝓡 n) y,
      0 ≤ ricciTensor (SliceManifold.metric F s n) y w w)
    (hS : ∀ s ∈ Icc a b, ∀ y : SliceManifold F s n,
      0 ≤ metricScalarAt (SliceManifold.metric F s n) y)
    (hcone : ∀ s ∈ Icc a b, ∀ y : SliceManifold F s n, ∀ w : TangentSpace (𝓡 n) y,
      |ricciTensor (SliceManifold.metric F s n) y w w| ≤
        metricScalarAt (SliceManifold.metric F s n) y *
          (SliceManifold.metric F s n).inner y w w)
    (hslice : ∀ s ∈ Icc a b, ∃ K : ℝ, ∀ y : SliceManifold F s n,
      metricScalarAt (SliceManifold.metric F s n) y ≤ K)
    (hc : ∀ z : (⊤ : TopologicalSpace.Opens (SliceManifold F a n)), ContinuousOn
      (fun s => metricScalarAt
        (SliceManifold.flowBoxMetric hI hIn hcompat ⊤ s) z) (Icc a b))
    (hd : ∀ z : (⊤ : TopologicalSpace.Opens (SliceManifold F a n)),
      ∀ s ∈ Ioo a b, DifferentiableAt ℝ
        (fun r => metricScalarAt (SliceManifold.flowBoxMetric hI hIn hcompat ⊤ r) z) s ∧
      |deriv (fun r => metricScalarAt
        (SliceManifold.flowBoxMetric hI hIn hcompat ⊤ r) z) s| ≤
          C * metricScalarAt (SliceManifold.flowBoxMetric hI hIn hcompat ⊤ s) z ^ 2)
    (y : SliceManifold F b n) :
    a ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart) := by
  classical
  let S := F.regularPartSpacetime hI hIn hcompat
  let A : TopologicalSpace.Opens (SliceManifold F a n) := ⊤
  let G := SliceManifold.flowBoxMetric hI hIn hcompat A
  let := SliceManifold.sigmaCompactSpace (F := F) (t := a) (n := n) hI hIn
  let := SliceManifold.sigmaCompactSpace_opens hI hIn A
  let := hconnected a ha
  let := hconnected b hb
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa using (NeZero.ne n)⟩
  have hInt : (interior I).OrdConnected :=
    (show Convex ℝ I from hI.convex).interior.ordConnected
  have hwindow : Icc a b ⊆ interior I := hInt.out ha hb
  have hsurv : ∀ z ∈ A, Icc a b ⊆ S.survivalTimes (z : F.regularPart) := by
    intro z _ r hr
    exact worldline_survives_forward_of_complete_connected_nonneg_ricci F hI hIn hcompat
      n z ha (hwindow hr) hr.1 hconnected hcomplete hRic
  have hflow := SliceManifold.isRicciFlowOn_flowBoxMetric hI hIn hcompat A hsurv
  let hru (s : ℝ) (hs : s ∈ Icc a b) := fun z hz => hsurv z hz hs
  let φ (s : ℝ) (hs : s ∈ Icc a b) :=
    SliceManifold.flowBoxMap hI hIn hcompat A s (hru s hs)
  have hscalar (s : ℝ) (hs : s ∈ Icc a b) (z : A) :
      metricScalarAt (G s) z = metricScalarAt (SliceManifold.metric F s n) (φ s hs z) := by
    dsimp only [G]
    rw [SliceManifold.flowBoxMetric_eq hI hIn hcompat A s (hru s hs)]
    exact metricScalarAt_localPull _ _ _ z
  have hstart : RiemannianMetricComplete (G a) := by
    dsimp only [G]
    rw [SliceManifold.flowBoxMetric_self hI hIn hcompat A]
    apply RiemannianMetricComplete.restrictOpen_of_isClosed _ (hcomplete a ha) A
    exact isClosed_univ
  let z₀ : A := ⟨Classical.choice inferInstance,by trivial⟩
  have honto := worldline_surjective_of_slice_scalar_bounds hflow hab (Subset.refl _) hC hc
    (fun z s hs => by rw [hscalar s hs]; exact hS s hs _)
    hd (by
      intro s hs
      obtain ⟨K,hK⟩ := hslice s hs
      exact ⟨K,fun z => by rw [hscalar s hs]; exact hK _⟩)
    (by
      intro s hs z w
      rw [SliceManifold.ricciTensor_flowBoxMetric hI hIn hcompat A s (hru s hs)]
      have he := hcone s hs (φ s hs z)
        (mfderiv (𝓡 n) (𝓡 n) (φ s hs) z w)
      have him := congrArg (fun k : SmoothRiemannianMetric (𝓡 n) A => k.inner z w w)
        (SliceManifold.flowBoxMetric_eq hI hIn hcompat A s (hru s hs))
      rw [localPullMetric_inner] at him
      rw [← hscalar s hs z,← him] at he
      exact he)
    hstart (SliceManifold.metric F b n) (φ b (right_mem_Icc.mpr hab))
    (SliceManifold.isLocalDiffeomorph_flowBoxMap hI hIn hcompat A b (hru b (right_mem_Icc.mpr hab)))
    (SliceManifold.injective_flowBoxMap hI hIn hcompat A b (hru b (right_mem_Icc.mpr hab)))
    (SliceManifold.flowBoxMetric_eq hI hIn hcompat A b (hru b (right_mem_Icc.mpr hab))) z₀
  obtain ⟨z,hz⟩ := honto y
  have he : S.survivalPoint ((z : SliceManifold F a n) : F.regularPart) b = (y : F.regularPart) :=
    congrArg (fun q : SliceManifold F b n => (q : F.regularPart)) hz
  have hzy := S.survivesTo_survivalPoint (hsurv z z.2 (right_mem_Icc.mpr hab))
  rw [he] at hzy
  have hback := (worldline_survival_reverse hzy).mem_survivalTimes
  simpa only [show S.time ((z : SliceManifold F a n) : F.regularPart) = a from
    (z : SliceManifold F a n).time_val] using hback

end RicciFlow.VolumeDichotomy
