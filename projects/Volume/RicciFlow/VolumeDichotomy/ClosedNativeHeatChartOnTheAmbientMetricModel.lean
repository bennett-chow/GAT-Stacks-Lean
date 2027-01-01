/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingMetricModelInNativeSliceCoordinates

/-! # A prescribed native heat chart as one open subset of the metric model -/

noncomputable section
open Set Function TopologicalSpace DifferentialGeometry Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u

/-- Restrict the physical metric identification to the entire overlap with the
chosen native heat chart and express this overlap as one open set of the
original metric model. Both coordinate maps take every point to the same slice
point. The pullback metric has the original physical age factor. -/
theorem prescribed_native_heat_chart_on_ambient_metric_model
    {I : Set ℝ} {F : MetricFlow.{u} I} {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (φ : F.RegularChart) {t : ℝ} (ht : t ∈ φ.openTimes) (hn : φ.dim = n)
    (g : SmoothRiemannianMetric (𝓡 n) M) (U : Opens M) (a : ℝ) (ha : 0 < a)
    (k : U → SliceManifold F t n) (hk : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ k)
    (metric : localPullMetric (SliceManifold.metric F t n) k hk =
      scaleMetric a ha (g.restrictOpen U)) :
    ∃ (V : Opens M) (sub : (V : Set M) ⊆ U) (l : V → φ.Carrier)
      (hl : IsLocalDiffeomorph (𝓡 n) (𝓡 φ.dim) ∞ l),
      (∀ y : U, y.val ∈ V ↔ k y ∈ range (φ.toSliceManifold ht hn)) ∧
      (∀ y : V, φ.toSliceManifold ht hn (l y) = k ⟨y.val,sub y.property⟩) ∧
      localPullMetric (φ.metric t) l hl = scaleMetric a ha (g.restrictOpen V) := by
  let D : Opens U := ⟨k ⁻¹' range (φ.toSliceManifold ht hn),
    (φ.isOpen_range_toSliceManifold ht hn).preimage hk.contMDiff.continuous⟩
  obtain ⟨l,hl,hit,pull⟩ := moving_metric_model_in_native_slice_coordinates φ ht hn
    (g.restrictOpen U) a ha k hk metric
  let V : Opens M := ⟨Subtype.val '' (D : Set U),U.isOpen.isOpenMap_subtype_val _ D.isOpen⟩
  have sub : (V : Set M) ⊆ U := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  have mem (y : U) : y.val ∈ V ↔ y ∈ D := by
    constructor
    · rintro ⟨z,hz,same⟩
      exact (show z = y from Subtype.ext same) ▸ hz
    · exact fun hy => ⟨y,hy,rfl⟩
  let j (y : V) : U := ⟨y.val,sub y.property⟩
  have dj : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ j := fun y =>
    isLocalDiffeomorphAt_subtypeCodRestrict (fun z : V => sub z.property)
      (isLocalDiffeomorph_subtype_val V y)
  have inD (y : V) : j y ∈ D := (mem (j y)).mp y.property
  let e (y : V) : D := ⟨j y,inD y⟩
  have de : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e := fun y =>
    isLocalDiffeomorphAt_subtypeCodRestrict inD (dj y)
  have comp := isLocalDiffeomorph_comp hl de
  refine ⟨V,sub,l ∘ e,comp,mem,fun y => hit (e y),?_⟩
  rw [← localPullMetric_comp _ _ _ hl de comp,pull,localPullMetric_scaleMetric]
  congr 1
  calc
    _ = localPullMetric (g.restrictOpen U) j dj := by
      rw [← localPullMetric_subtype_val (g.restrictOpen U) D,
        localPullMetric_comp _ _ _ _ _ dj]
      rfl
    _ = localPullMetric (localPullMetric g (Subtype.val : U → M)
        (isLocalDiffeomorph_subtype_val U)) j dj :=
      congrArg (fun h => localPullMetric h j dj) (localPullMetric_subtype_val g U).symm
    _ = _ := (localPullMetric_comp g Subtype.val j (isLocalDiffeomorph_subtype_val U) dj
      (isLocalDiffeomorph_subtype_val V)).trans (localPullMetric_subtype_val g V)

end RicciFlow.VolumeDichotomy
