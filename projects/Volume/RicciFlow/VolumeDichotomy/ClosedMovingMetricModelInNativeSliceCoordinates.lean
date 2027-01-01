/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMetricModelAlongRegularFiberHomotheties
import RicciFlow.Bamler.MetricFlow.SliceMetric

/-! # The metric on the overlap with a prescribed native heat chart -/
noncomputable section
open Set Function TopologicalSpace DifferentialGeometry Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I} {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- Write a moving model chart in the spatial coordinates of the original heat
chart at one time. The map agrees with the specified point in the native slice
and pulls the chart metric back to the same age-scaled model metric. -/
theorem moving_metric_model_in_native_slice_coordinates (φ : F.RegularChart) {t : ℝ}
    (ht : t ∈ φ.openTimes) (hn : φ.dim = n) (g : SmoothRiemannianMetric (𝓡 n) M)
    (a : ℝ) (ha : 0 < a) (k : M → SliceManifold F t n)
    (hk : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ k)
    (metric : localPullMetric (SliceManifold.metric F t n) k hk = scaleMetric a ha g) :
    let e := φ.toSliceManifold ht hn
    let U : Opens M := ⟨k ⁻¹' range e,
      (φ.isOpen_range_toSliceManifold ht hn).preimage hk.contMDiff.continuous⟩
    ∃ (l : U → φ.Carrier) (hl : IsLocalDiffeomorph (𝓡 n) (𝓡 φ.dim) ∞ l),
      (∀ y, e (l y) = k y.val) ∧ localPullMetric (φ.metric t) l hl =
        scaleMetric a ha (g.restrictOpen U) := by
  classical
  intro e U
  choose l hit using fun y : U => (show k y.val ∈ range e from y.2)
  have same : e ∘ l = k ∘ (Subtype.val : U → M) := funext hit
  have em := φ.isOpenEmbedding_toSliceManifold ht hn
  have reg := φ.isLocalDiffeomorph_toSliceManifold ht hn
  have inc := isLocalDiffeomorph_subtype_val (I := 𝓡 n) U
  have hcomp := isLocalDiffeomorph_comp hk inc
  have cont : Continuous l := em.isInducing.continuous_iff.mpr
    (same.symm ▸ hcomp.contMDiff.continuous)
  have hl : IsLocalDiffeomorph (𝓡 n) (𝓡 φ.dim) ∞ l := fun y =>
    isLocalDiffeomorphAt_of_comp_right cont.continuousAt (reg (l y)) ((same.symm ▸ hcomp) y)
  refine ⟨l,hl,hit,?_⟩
  rw [← φ.localPullMetric_sliceMetric ht hn,
    localPullMetric_comp _ _ _ reg hl (same.symm ▸ hcomp)]
  have congrPull (j j' : U → SliceManifold F t n) (eqn : j = j')
      (hj : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ j) (hj' : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ j') :
      localPullMetric (SliceManifold.metric F t n) j hj =
        localPullMetric (SliceManifold.metric F t n) j' hj' := by subst j'; rfl
  rw [congrPull _ _ same _ hcomp,← localPullMetric_comp _ _ _ hk inc hcomp,metric,
    localPullMetric_scaleMetric,localPullMetric_subtype_val]

end RicciFlow.VolumeDichotomy
